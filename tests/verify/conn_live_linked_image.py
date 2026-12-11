#!/usr/bin/env python3
"""Compare linked connection phase instructions and portable caller frames with the reviewed images."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy

shared = runpy.run_path(str(Path(__file__).with_name("wake_at_linked_image.py")))
ROOT, TARGETS = shared["ROOT"], shared["TARGETS"]
linked_address = shared["linked_address"]
text_bytes = shared["text_bytes"]
disassembly = shared["disassembly"]
LEAF = "libp2p_conn_live"
X86 = (
    (0, 3, "mov rdx, qword ptr [rdi]"),
    (3, 4, "sub rdx, 0x3"),
    (7, 2, "xor eax, eax"),
    (9, 5, "mov ecx, 0x1"),
    (14, 4, "cmp rdx, 0x4"),
    (18, 4, "cmovb rax, rcx"),
    (22, 3, "mov qword ptr [rsi], rax"),
    (25, 2, "xor eax, eax"),
    (27, 1, "ret"),
)

# Exact phase copy, two argument pointers and Boolean result load.
FRAMES = {
    "arm64": ("b9400669 f90033e9 910183e0 9101a3e1", "f94037e0"),
    "riscv64": ("0044e283 f896 1888 18ac", "7566"),
    "x86_64": ("8b4304 4889442420 488d7c2420 488d742428", "488b442428 4885c0"),
}

# Stack allocation, phase slot, allocation instruction and original call edges.
CALLERS = {
    "arm64": {
        "libp2p_conn_process": (256, 96, "a9b07bfd", {52: "b4001360", 352: "b4000a00"}),
        "libp2p_drain": (112, 96, "a9b97bfd", {128: "b40000e0"}),
    },
    "riscv64": {
        "libp2p_conn_process": (272, 112, "716d", {42: "1a050063", 274: "cd45"}),
        "libp2p_drain": (128, 112, "7119", {112: "c911"}),
    },
    "x86_64": {
        "libp2p_conn_process": (200, 32, "4881ecc8000000", {40: "0f8495020000", 371: "0f844a010000"}),
        "libp2p_drain": (56, 32, "4883ec38", {123: "7414"}),
    },
}


def check_callers(runner, target, isa, leaf, nm, listing):
    expected = {}
    positions = {address: index for index, (address, _, _) in enumerate(listing)}
    for owner, (extent, slot, allocation, edges) in CALLERS[isa].items():
        base = linked_address(runner, target, 1, nm, owner)
        alloc_index = positions[base] + (6 if isa == "x86_64" else 0)
        if listing[alloc_index][1] != allocation or slot % 8 or slot + 16 > extent:
            raise ValueError(f"{runner}: {owner} has a different stack allocation")
        for offset, branch_bytes in edges.items():
            expected[base + offset] = (owner, offset, extent, slot, branch_bytes)
    calls = []
    for index, (address, _, operation) in enumerate(listing):
        branch = re.match(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?: |$)", operation)
        if not branch or int(branch[1], 16) != leaf:
            continue
        if address not in expected:
            raise ValueError(f"{runner}: unexpected connection phase call at {address:#x}")
        owner, offset, extent, slot, branch_bytes = expected.pop(address)
        prefix, suffix = (part.split() for part in FRAMES[isa])
        suffix.append(branch_bytes)
        before = [row[1] for row in listing[index - len(prefix):index]]
        after = [row[1] for row in listing[index + 1:index + 1 + len(suffix)]]
        if before != prefix or after != suffix:
            raise ValueError(f"{runner}: {owner}+{offset} has different argument or result bytes")
        calls.append({"caller": owner, "offset": offset, "frame": extent, "input_slot": slot, "output_slot": slot + 8, "setup": before, "result": after})
    if expected:
        raise ValueError(f"{runner}: missing connection phase call edges {sorted(expected)}")
    return calls


def check_x86(listing, leaf, size):
    decoded = []
    for address, raw, op in listing:
        if not leaf <= address < leaf + size:
            continue
        decoded.append((address - leaf, len(raw) // 2, op))
    if tuple(decoded) != X86:
        raise ValueError(f"x86 connection phase decode differs: {decoded}")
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
        raise ValueError("expected three checked connection phase instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: connection phase image differs at {leaf:#x}")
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
