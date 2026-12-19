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

# Each kind guard and the entire route to the shared address check.
# The offset and bytes are relative to the entry of CheckEvent.
FRAMES = {
    "arm64": (
        (0x38, "f100049f 54000081 f100e07f 54002423 14000124"),
        (0xc8, "f1001c9f 540001e1 f102007f 54001fa3 f9401c05 f100c4bf 54001f42 f9403805 f10008bf 54001ee2 f10000bf 54000080 f942f845 f10000bf 54001e40 140000f5"),
        (0x47c, "f100609f 54000241 f101007f 54000203 f942f845 f10000bf 540001a0 d2a00029 91010529 eb09007f 54000122 f9401c05 d2a00029 eb0900bf 540000a2 d1010066 eb0500df 54000043 14000005"),
    ),
    "x86_64": (
        (0x3c, "4983f801 750f 4883f938 0f82f9040000 e902050000"),
        (0xd0, "4983f807 7545 4881f980000000 0f8262040000 488b4738 4883f831 0f8354040000 488b4770 4883f802 0f8346040000 4883f800 7411 488b82f0050000 4883f800 0f842f040000 e938040000"),
        (0x509, "4983f818 7536 4883f940 7230 488b82f0050000 4883f800 7423 4881f941000100 731a 488b4738 483d00000100 730e 4989c9 4983e940 4939c1 7202 eb0e"),
    ),
    "riscv64": (
        (0x30, "00100293 00571863 03800293 4056ee63 4280006f"),
        (0xbc, "00700293 02571a63 08000293 3856e863 03853783 03100293 3857f263 07053783 00200293 3657fc63 00078663 5f063783 36078663 3780006f"),
        (0x414, "01800293 04571063 04000293 0256ec63 5f063783 02078863 00100293 01029293 04128293 0256f063 03853783 00100293 01029293 0057f863 fc068813 00f86463 0140006f"),
    ),
}
ADDRESS_CALL = {
    "arm64": (0x4dc, "91006000", "a8c17bfd d65f03c0"),
    "x86_64": (0x557, "4883c718", "4883c408 c3"),
    "riscv64": (0x46c, "01850513", "00813083 01010113 00008067"),
}
PUBLIC_ARGUMENTS = {
    "arm64": (0x80, "eb1802ff 54000142 14000068 aa1b03e2", 0x228,
              "cb170309 f90033e9 aa1703e0 910183e1 17ffff95"),
    "x86_64": (0x60, "488b3c24 483b7c2408 7328 e99e010000", 0x20e,
               "488b442408 4829f8 4889442420 488d742420 4c89fa e948feffff"),
    "riscv64": (0x58, "016afe63 8556 a299", 0x1a4,
                "415b02b3 f896 188c 8666 bd4d"),
}
PUBLIC_STATUS = {
    "arm64": (0x90, "aa0003e9 d2800060 b5000b89", 0x20c),
    "x86_64": (0x70, "4889c1 b803000000 4885c9 0f8579010000", 0x1ff),
    "riscv64": (0x60, "82aa 450d 10029f63", 0x186),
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
    offset, setup, guard = ADDRESS_CALL[isa]
    at = positions[caller + offset]
    if listing[at - 1][1] != setup or not resolved(listing[at][2], CALLS, leaf):
        raise ValueError(f"{runner}: CheckEvent does not pass event + 24 to {LEAF}")
    if [raw for _, raw, _ in listing[at + 1:at + 1 + len(guard.split())]] != guard.split():
        raise ValueError(f"{runner}: address status is changed in the event epilogue")
    calls = []
    for event, (tag, pattern) in zip(("ACCEPTED", "DIAL", "DATAGRAM"), FRAMES[isa], strict=True):
        start = positions[caller + tag]
        route = listing[start:start + len(pattern.split())]
        if [raw for _, raw, _ in route] != pattern.split():
            raise ValueError(f"{runner}: {event} guards differ")
        if not resolved(route[-1][2], JUMPS, listing[at - 1][0]):
            raise ValueError(f"{runner}: {event} does not reach the shared call")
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
    before, guard, after, setup = PUBLIC_ARGUMENTS[isa]
    for start, expected in ((before, guard), (after, setup)):
        pos = positions[public + start]
        if [raw for _, raw, _ in listing[pos:pos + len(expected.split())]] != expected.split():
            raise ValueError(f"{runner}: event pointer, extent or state setup differs")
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
