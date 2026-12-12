#!/usr/bin/env python3
"""Compare linked CheckAddr instructions and portable caller frames with the reviewed images."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess

shared = runpy.run_path(str(Path(__file__).resolve().parents[2] / "tests/verify/wake_at_linked_image.py"))
ROOT, TARGETS = shared["ROOT"], shared["TARGETS"]
linked_address = shared["linked_address"]
text_bytes = shared["text_bytes"]
disassembly = shared["disassembly"]
LEAF = "libp2p_check_addr"

CALLER = "libp2p_check_event"
PUBLIC = "libp2p_step"
CALLS = {"call", "callq", "bl", "jal"}
JUMPS = {"jmp", "jmpq", "b", "j"}
BRANCH = re.compile(r"^([a-z.]+) (?:ra, )?(0x[0-9a-f]+)(?:\s|$)")

# Each tuple records the event tag instruction and its skip, then address
# setup, call and status-preserving epilogue jump. All offsets are local.
FRAMES = {
    "arm64": (
        (0x8c, "f10006bf 54000081", 0x98, "91006260", "14000170"),
        (0xec, "f1001ebf 540002e1", 0x144, "91006260", "14000145"),
        (0x5c4, "f10062bf 54000441", 0x648, "91006260", "14000004"),
    ),
    "x86_64": (
        (0x83, "4983fc01 750e", 0x8d, "488d7b18", "e9ff040000"),
        (0xd9, "4983fc07 7556", 0x12b, "488d7b18", "e961040000"),
        (0x529, "4983fc18 755e", 0x586, "488d7b18", "eb09"),
    ),
    "riscv64": (
        (0x62, "4285 00599763", 0x6c, "01848513", "a4e1"),
        (0x92, "429d 02599e63", 0xca, "01848513", "a4ad"),
        (0x2ee, "42e1 04599163", 0x32c, "01848513", "a021"),
    ),
}
EPILOGUE = {
    "arm64": (0x65c, "a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8c67bfd d65f03c0"),
    "x86_64": (0x596, "4883c428 415f 415e 415d 415c 5d 5b c3"),
    "riscv64": (0x338, "6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6165 8082"),
}
PUBLIC_STATUS = {
    "arm64": (0x90, "aa0003e9 d2800060 b50009a9", 0x1d0),
    "x86_64": (0x70, "4889c1 b803000000 4885c9 0f8541010000", 0x1c7),
    "riscv64": (0x60, "82aa 450d 0e029a63", 0x15c),
}
X86 = ("mov rcx, qword ptr [rdi]", "mov rdx, qword ptr [rdi + 0x8]",
       "and rcx, -0x3", "xor rcx, 0x4", "shr rdx, 0x10", "xor eax, eax",
       "or rcx, rdx", "setne al", "add eax, eax", "ret")
X86_WIDTH = (3, 4, 4, 4, 4, 2, 3, 3, 2, 1)


def resolved(op, choices, destination):
    branch = BRANCH.match(op)
    return bool(branch and branch[1] in choices and int(branch[2], 16) == destination)


def check_frames(runner, isa, listing, leaf, caller):
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    offset, guard = EPILOGUE[isa]
    epilogue = caller + offset
    at = positions[epilogue]
    if [raw for _, raw, _ in listing[at:at + len(guard.split())]] != guard.split():
        raise ValueError(f"{runner}: address status is changed in the event epilogue")
    calls = []
    for event, (tag, pattern, offset, setup, jump) in zip(
            ("ACCEPTED", "DIAL", "DATAGRAM"), FRAMES[isa]):
        start = positions[caller + tag]
        if [raw for _, raw, _ in listing[start:start + 2]] != pattern.split():
            raise ValueError(f"{runner}: {event} kind test differs")
        at = positions[caller + offset]
        if listing[at - 1][1] != setup or not resolved(listing[at][2], CALLS, leaf):
            raise ValueError(f"{runner}: {event} does not pass its aligned address to {LEAF}")
        if listing[at + 1][1] != jump or not resolved(listing[at + 1][2], JUMPS, epilogue):
            raise ValueError(f"{runner}: {event} does not forward its status")
        calls.append({"caller": CALLER, "event": event, "offset": offset, "address_offset": 24})
    return calls


def check_caller(runner, target, isa, leaf, size, nm, listing):
    caller = linked_address(runner, target, 4, nm, CALLER)
    public_symbol = "_" + PUBLIC if target.startswith("macos-") else PUBLIC
    public = linked_address(runner, target, 4, nm, public_symbol)
    calls = check_frames(runner, isa, listing, leaf, caller)
    locations = {caller + call["offset"] for call in calls}
    actual = set()
    for address, _, operation in listing:
        branch = BRANCH.match(operation)
        if branch and leaf <= int(branch[2], 16) < leaf + size:
            if address not in locations or not resolved(operation, CALLS, leaf):
                raise ValueError(f"{runner}: unexpected CheckAddr edge at {address:#x}")
            actual.add(address)
    if actual != locations:
        raise ValueError(f"{runner}: missing CheckAddr caller")
    offset, bytes_after, reject = PUBLIC_STATUS[isa]
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    at = positions[public + offset]
    status = listing[at + 1:at + 1 + len(bytes_after.split())]
    if not resolved(listing[at][2], CALLS, caller) or [raw for _, raw, _ in status] != bytes_after.split():
        raise ValueError(f"{runner}: libp2p_step does not map nonzero status to INVALID_EVENT")
    if f"0x{public + reject:x}" not in status[-1][2].split():
        raise ValueError(f"{runner}: libp2p_step status check branches to a different location")
    return calls


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "check-addr-test.o":
            raise ValueError(f"{runner}: expected one map definition of {symbol} in the vector object")
        return int(found[0][0], 16)
    symbols = subprocess.check_output([nm, "--defined-only", str(runner)], text=True)
    found = re.findall(r"^([0-9a-fA-F]+)\s+[tT]\s+" + re.escape(symbol) + r"$",
                       symbols, re.M)
    if len(found) != 1:
        raise ValueError(f"{runner}: expected one definition of {symbol}")
    return int(found[0], 16)


def check_vector_entry(runner, system, isa, model, nm, objdump):
    leaf = vector_address(runner, system, nm, LEAF)
    direct = ("_" if system == "macos" else "") + "test_libp2p_check_addr"
    wrapped = ("_" if system == "macos" else "") + "test_libp2p_check_event"
    entry = vector_address(runner, system, nm, direct)
    wrapper = vector_address(runner, system, nm, wrapped)
    caller = vector_address(runner, system, nm, CALLER)
    if text_bytes(runner, leaf, len(model), objdump) != model:
        raise ValueError(f"{runner}: vector executable has different {LEAF} bytes")
    listing = disassembly(runner, objdump, isa)
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    if not resolved(listing[positions[entry]][2], JUMPS, leaf):
        raise ValueError(f"{runner}: direct test must tail-branch to {LEAF}")
    check_frames(runner, isa, listing, leaf, caller)
    window = listing[positions[wrapper]:positions[wrapper] + 18]
    if sum(resolved(op, CALLS, caller) for _, _, op in window) != 1:
        raise ValueError(f"{runner}: vector wrapper must call the checked event frame")


def check_x86(listing, leaf, size):
    rows = [(len(raw) // 2, op.replace("0xfffffffffffffffd", "-0x3"))
            for address, raw, op in listing if leaf <= address < leaf + size]
    if rows != list(zip(X86_WIDTH, X86)):
        raise ValueError(f"x86 CheckAddr decode differs: {rows}")
    return len(rows)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--runner", type=Path)
    parser.add_argument("--vectors-runner", type=Path, required=True)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    options = parser.parse_args()
    os_name, isa = options.target.split("-", 1)
    runner = options.runner or ROOT / "build" / options.target / ("runner.exe" if os_name == "windows" else "runner")
    model = json.loads(options.model.read_text())
    if set(model) != {"arm64", "x86_64", "riscv64"}:
        raise ValueError("expected three checked CheckAddr instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: CheckAddr image differs at {leaf:#x}")
    check_vector_entry(options.vectors_runner, os_name, isa, expected, options.nm, options.objdump)
    listing = disassembly(runner, options.objdump, isa)
    result = {
        "target": options.target,
        "entry": LEAF,
        "address": leaf,
        "image_bytes": len(actual),
        "image_sha256": hashlib.sha256(actual).hexdigest(),
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "vectors_sha256": hashlib.sha256(options.vectors_runner.read_bytes()).hexdigest(),
        "calls": check_caller(runner, options.target, isa, leaf, len(expected), options.nm, listing),
    }
    if isa == "x86_64":
        result["decoded_instructions"] = check_x86(listing, leaf, len(expected))
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
