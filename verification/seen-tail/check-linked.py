#!/usr/bin/env python3
"""Compare linked SeenTail instructions and direct test entries with the reviewed images."""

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

# Expiry now computes its row directly. Reject every incoming production edge.
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")


def check_caller(runner, leaf, size, listing):
    for address, _, operation in listing:
        branch = BRANCH.match(operation)
        if branch and leaf <= int(branch[2], 16) < leaf + size:
            raise ValueError(f"{runner}: unexpected SeenTail edge at {address:#x}")
    return []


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
    expiry = vector_address(runner, system, nm, "libp2p_seen_expire")
    adapter = vector_address(runner, system, nm,
        "_test_seen_expire" if system == "macos" else "test_seen_expire")
    for source, destination in ((entry, leaf), (adapter, expiry)):
        op = BRANCH.match(listing[positions[source]][2])
        if not op or op[1] not in {"b", "j", "jmp", "jmpq"} or int(op[2], 16) != destination:
            raise ValueError(f"{runner}: direct test at {source:#x} has the wrong tail branch")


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
        "calls": check_caller(runner, leaf, len(expected), listing),
    }
    if isa == "x86_64":
        result["decoded_instructions"] = check_x86(listing, leaf, len(expected))
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
