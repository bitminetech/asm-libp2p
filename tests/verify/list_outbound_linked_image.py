#!/usr/bin/env python3
"""Compare linked ListOutbound instructions and portable caller frames with the reviewed images."""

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
LEAF = "libp2p_list_outbound"
X86 = (
    (0, 3, "mov rsi, qword ptr [rsi]"),
    (3, 3, "mov eax, dword ptr [rdi + 4*rsi]"),
    (6, 7, "imul rax, rax, 0xb8"),
    (13, 7, "add rax, qword ptr [rdx + 0x530]"),
    (20, 3, "add rax, rdx"),
    (23, 4, "mov rax, qword ptr [rax + 0x48]"),
    (27, 4, "and rax, 0x1"),
    (31, 3, "mov qword ptr [rcx], rax"),
    (34, 2, "xor eax, eax"),
    (36, 1, "ret"),
)
CALLER = "libp2p_keep_outbound"

# Exact linked prologue, frame extent, argument/result slots and direct edges.
FRAMES = {
    "x86_64": (
        "53 55 4154 4155 4156 4157 4883ec38", 56, 32, (88, 159, 215),
        ("4889742420 4889df 488d742420 488b542418 488d4c2428",) * 3,
        "488b442428",
    ),
    "arm64": (
        "a9b97bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb",
        112, 96, (88, 152, 192),
        ("f90033f7 aa1303e0 910183e1 aa1a03e2 9101a3e3",) * 2
        + ("f90033f8 aa1303e0 910183e1 aa1a03e2 9101a3e3",),
        "f94037e0",
    ),
    "riscv64": (
        "7119 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee",
        128, 112, (68, 102, 126),
        ("f8d6 8526 188c 8662 18b4",) * 2 + ("f8da 8526 188c 8662 18b4",),
        "7566",
    ),
}


def check_callers(runner, target, isa, leaf, nm, listing):
    prologue, frame, slot, offsets, setups, suffix = FRAMES[isa]
    base = linked_address(runner, target, max(offsets) + 1, nm, CALLER)
    positions = {address: index for index, (address, _, _) in enumerate(listing)}
    start = positions[base]
    encoded_prologue = prologue.split()
    actual_prologue = [row[1] for row in listing[start:start + len(encoded_prologue)]]
    if actual_prologue != encoded_prologue or slot % 8 or slot + 16 > frame:
        raise ValueError(f"{runner}: unexpected outbound caller frame")
    if len(offsets) != len(setups):
        raise ValueError("incomplete reviewed outbound caller metadata")
    expected = {base + offset: setup.split() for offset, setup in zip(offsets, setups)}
    calls = []
    for index, (address, _, operation) in enumerate(listing):
        branch = re.match(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?: |$)", operation)
        if not branch or int(branch[1], 16) != leaf:
            continue
        setup = expected.pop(address, None)
        if setup is None:
            raise ValueError(f"{runner}: unexpected outbound call at {address:#x}")
        before = [row[1] for row in listing[index - len(setup):index]]
        after = listing[index + 1][1]
        if before != setup or after != suffix:
            raise ValueError(f"{runner}: outbound call at {address:#x} has different argument or result bytes")
        calls.append({"caller": CALLER, "offset": address - base, "frame": frame,
                      "index_slot": slot, "output_slot": slot + 8, "setup": before, "result": after})
    if expected:
        raise ValueError(f"{runner}: missing outbound call edges {sorted(expected)}")
    return calls


def check_x86(listing, leaf, size):
    decoded = []
    for address, raw, op in listing:
        if not leaf <= address < leaf + size:
            continue
        decoded.append((address - leaf, len(raw) // 2, op))
    if tuple(decoded) != X86:
        raise ValueError(f"x86 ListOutbound decode differs: {decoded}")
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
        raise ValueError("expected three checked ListOutbound instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: ListOutbound image differs at {leaf:#x}")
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
