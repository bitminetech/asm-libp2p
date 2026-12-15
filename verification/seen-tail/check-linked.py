#!/usr/bin/env python3
"""Compare linked SeenTail instructions and portable caller frames with the reviewed images."""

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
LEAF = "libp2p_seen_tail"
X86 = (
    (0, 7, "mov rcx, qword ptr [rdi + 0x600]"),
    (7, 7, "mov rdx, qword ptr [rdi + 0x5f8]"),
    (14, 7, "mov r8, qword ptr [rdi + 0x560]"),
    (21, 3, "sub rdx, rcx"),
    (24, 3, "mov rax, rdx"),
    (27, 4, "sar rax, 0x3f"),
    (31, 3, "and rax, r8"),
    (34, 3, "add rdx, rax"),
    (37, 4, "imul rdx, rdx, 0x60"),
    (41, 7, "add rdx, qword ptr [rdi + 0x558]"),
    (48, 3, "neg rcx"),
    (51, 4, "sar rcx, 0x3f"),
    (55, 3, "and rdx, rcx"),
    (58, 3, "mov qword ptr [rsi], rdx"),
    (61, 2, "xor eax, eax"),
    (63, 1, "ret"),
)

# Offsets and bytes of the actual expiry frame, including state and output
# pointers, status/sentinel guards, timestamp test and the loop increment.
CALLER = "libp2p_seen_expire"
DROP = "libp2p_seen_drop_tail"
FRAMES = {
    "arm64": (128, 96, 36, 44, 164,
        "a9b87bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb f9400b93 f9419f74",
        "aa1b03e0 910183e1",
        "b50003a0 f94033e0 b4000360 8b000360 f9401409 8b140129 eb13013f 540002c8 aa1b03e0 910183e1 9101a3e2 9101c3e3 9101e3e4",
        "f942ff69 f943036a f942b36b eb0a0129 8b0b012a 9a8a2129 f94033e0 f9403be2 8b000360 8b020362 f9003be9 9101a3e1 91180363"),
    "x86_64": (72, 32, 25, 33, 170,
        "53 55 4154 4155 4156 4157 4883ec48 498b5e10 498baf38030000",
        "4c89ff 488d742420",
        "4885c0 757f 488b442420 4885c0 7475 4c01f8 488b4828 4801e9 4839d9 7766 4c89ff 488d742420 488d542428 488d4c2430 4c8d442438",
        "498b87f8050000 492b8700060000 4889c1 48c1f93f 49238f60050000 4801c8 488b7c2420 488d742428 488b542430 4889442430 4c01ff 4c01fa 498d8f00060000"),
    "riscv64": (144, 112, 36, 40, 124,
        "7175 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 010d3483 338cb903",
        "8566 188c",
        "e921 7546 c531 9566 02853283 92ca 0454e163 8566 188c 18b0 0114 0138",
        "5f8cb283 600cb303 560cb383 406282b3 43f2d313 00737333 929a 7546 18ac 660a e116 9566 9666 600c8693"),
}
BRANCH = re.compile(r"^(callq?|bl|jal|j[a-z.]*|b[a-z.]*) (?:ra, )?(0x[0-9a-f]+)(?:\s|$)")
CALLS = {"call", "callq", "bl", "jal"}


def resolved(op, choices, destination):
    branch = BRANCH.match(op)
    return bool(branch and branch[1] in choices and int(branch[2], 16) == destination)


def check_frame(runner, isa, listing, leaf, caller, metadata, drop):
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    frame, slot, loop, call_offset, exit_offset, prologue, setup, result, packing = FRAMES[isa]
    prologue, setup, result = [field.split() for field in (prologue, setup, result)]
    if slot % 8 or slot + 8 > frame:
        raise ValueError(f"{runner}: invalid expiry output span")
    start = positions[caller]
    at = positions[caller + call_offset]
    if [row[1] for row in listing[start:at - len(setup)]] != prologue:
        raise ValueError(f"{runner}: unexpected expiry frame or time/TTL reads")
    if listing[at - len(setup)][0] != caller + loop or [row[1] for row in listing[at - len(setup):at]] != setup:
        raise ValueError(f"{runner}: different expiry argument bytes")
    if not resolved(listing[at][2], CALLS, leaf):
        raise ValueError(f"{runner}: expiry lookup call is not resolved to {LEAF}")
    after = at + 1 + len(result)
    if [row[1] for row in listing[at + 1:after]] != result:
        raise ValueError(f"{runner}: different expiry status, offset or timestamp bytes")
    if not resolved(listing[after][2], CALLS, metadata):
        raise ValueError(f"{runner}: expiry metadata call is unresolved")
    after += 1
    if [r[1] for r in listing[after:after+len(packing.split())]] != packing.split():
        raise ValueError(f"{runner}: invalid drop request")
    after += len(packing.split())
    if not resolved(listing[after][2], CALLS, drop):
        raise ValueError(f"{runner}: live expiry falls through to a different target")
    if not resolved(listing[after + 1][2], {"jmp", "jmpq", "b", "j"}, caller + loop):
        raise ValueError(f"{runner}: expiry does not repeat the lookup after a removal")
    if listing[after + 2][0] != caller + exit_offset:
        raise ValueError(f"{runner}: inconsistent expiry guard destination")
    return {"caller": CALLER, "offset": call_offset, "frame": frame, "slot": slot, "consumer": DROP}


def check_caller(runner, target, isa, leaf, size, nm, listing):
    caller = linked_address(runner, target, 4, nm, CALLER)
    drop = linked_address(runner, target, 4, nm, DROP)
    metadata = linked_address(runner, target, 4, nm, "libp2p_seen_args")
    frame = check_frame(runner, isa, listing, leaf, caller, metadata, drop)
    for address, _, operation in listing:
        branch = BRANCH.match(operation)
        if branch and leaf <= int(branch[2], 16) < leaf + size:
            if address != caller + frame["offset"] or not resolved(operation, CALLS, leaf):
                raise ValueError(f"{runner}: unexpected SeenTail edge at {address:#x}")
    return [frame]


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "seen-tail-test.o":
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
    entry = vector_address(runner, system, nm, "_test_libp2p_seen_tail" if system == "macos" else "test_libp2p_seen_tail")
    if text_bytes(runner, leaf, len(model), objdump) != model:
        raise ValueError(f"{runner}: vector executable has different {LEAF} bytes")
    listing = disassembly(runner, objdump, isa)
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    if not resolved(listing[positions[entry]][2], {"b", "j", "jmp", "jmpq"}, leaf):
        raise ValueError(f"{runner}: direct test must tail-branch to {LEAF}")
    caller = vector_address(runner, system, nm, CALLER)
    drop = vector_address(runner, system, nm, DROP)
    expiry_wrapper = vector_address(runner, system, nm,
        "_test_seen_expire" if system == "macos" else "test_seen_expire")
    metadata = vector_address(runner, system, nm, "libp2p_seen_args")
    check_frame(runner, isa, listing, leaf, caller, metadata, drop)
    expected_calls = [address for address, _, op in listing[positions[expiry_wrapper]:positions[expiry_wrapper] + 17]
        if resolved(op, CALLS, caller)]
    if len(expected_calls) != 1:
        raise ValueError(f"{runner}: vector expiry entry must call the checked production frame")


def check_x86(listing, leaf, size):
    decoded = []
    for address, raw, op in listing:
        if not leaf <= address < leaf + size:
            continue
        decoded.append((address - leaf, len(raw) // 2, op))
    if tuple(decoded) != X86:
        raise ValueError(f"x86 SeenTail decode differs: {decoded}")
    return len(decoded)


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
        raise ValueError("expected three checked SeenTail instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: SeenTail image differs at {leaf:#x}")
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
