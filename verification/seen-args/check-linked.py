#!/usr/bin/env python3
"""Compare linked SeenArgs instructions and portable caller frames with the reviewed images."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy

shared = runpy.run_path(str(Path(__file__).resolve().parents[2] / "tests/verify/wake_at_linked_image.py"))
ROOT, TARGETS = shared["ROOT"], shared["TARGETS"]
linked_address = shared["linked_address"]
text_bytes = shared["text_bytes"]
disassembly = shared["disassembly"]
LEAF = "libp2p_seen_args"
X86 = (
    (0, 7, "mov rax, qword ptr [rdi + 0x568]"),
    (7, 3, "mov qword ptr [rsi], rax"),
    (10, 7, "mov rax, qword ptr [rdi + 0x560]"),
    (17, 3, "shl rax"),
    (20, 3, "mov qword ptr [rdx], rax"),
    (23, 7, "mov rax, qword ptr [rdi + 0x558]"),
    (30, 3, "mov qword ptr [rcx], rax"),
    (33, 7, "mov qword ptr [r8], 0x60"),
    (40, 2, "xor eax, eax"),
    (42, 1, "ret"),
)

def call_target(operation):
    branch = re.match(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?: |$)", operation)
    return int(branch[1], 16) if branch else None


def check_callers(runner, target, isa, leaf, nm, listing):
    positions = {address: index for index, (address, _, _) in enumerate(listing)}
    verifier = runpy.run_path(str(ROOT / "verification/seen-find/check-linked.py"))
    found = {}
    for symbol in verifier["PATHS"][isa]:
        metadata, _, _ = verifier["lookup_calls"](runner, target, isa, nm, listing, positions, symbol)
        found[linked_address(runner, target, 1, nm, symbol) + metadata["offset"]] = metadata
    calls = []
    for i, (address, _, operation) in enumerate(listing):
        if call_target(operation) != leaf:
            continue
        if address in found:
            metadata = found.pop(address)
            if metadata["target"] != LEAF or call_target(operation) != leaf:
                raise ValueError(f"{runner}: invalid lookup metadata edge")
            calls.append(dict(metadata, consumer="libp2p_seen_find"))
            continue
        raise ValueError(f"{runner}: unexpected metadata call at {address:#x}")
    if found:
        raise ValueError(f"{runner}: missing metadata call edges {sorted(found)}")
    return calls


def check_x86(listing, leaf, size):
    decoded = []
    for address, raw, op in listing:
        if not leaf <= address < leaf + size:
            continue
        decoded.append((address - leaf, len(raw) // 2, op))
    if tuple(decoded) != X86:
        raise ValueError(f"x86 SeenArgs decode differs: {decoded}")
    return len(decoded)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--runner", type=Path)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    options = parser.parse_args()
    os_name, isa = options.target.split("-", 1)
    runner = options.runner or ROOT / "build" / options.target / ("runner.exe" if os_name == "windows" else "runner")
    model = json.loads(options.model.read_text())
    if set(model) != {"arm64", "x86_64", "riscv64"}:
        raise ValueError("expected three checked SeenArgs instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: SeenArgs image differs at {leaf:#x}")
    listing = disassembly(runner, options.objdump, isa)
    result = {
        "target": options.target,
        "entry": LEAF,
        "address": leaf,
        "image_bytes": len(actual),
        "image_sha256": hashlib.sha256(actual).hexdigest(),
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "calls": check_callers(runner, options.target, isa, leaf, options.nm, listing),
    }
    if isa == "x86_64":
        result["decoded_instructions"] = check_x86(listing, leaf, len(expected))
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
