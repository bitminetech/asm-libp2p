#!/usr/bin/env python3
"""Compare linked peer connection count instructions and original caller setup and continuations with the reviewed images."""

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
LEAF = "libp2p_peer_conns"
# Bind the frame and the peer index, result slot, limit, and successful bind.
CALLERS = {
    "arm64": {
        "libp2p_peer_bind": ("a9ae7bfd", 0x518,
            "f9429b69 8b090369 cb090289 d280170a 9aca0929 f90033e9 aa1b03e0 910183e1 9101a3e2",
            "f94037e9 f100113f 54000162 f94033e9 f9000a69"),
    },
    "riscv64": {
        "libp2p_peer_bind": ("7169", 0x3a6,
            "530cb283 92e6 405902b3 0b800313 0262d2b3 f896 8566 188c 18b0",
            "7566 4291 02557163 72c6 0054b823"),
    },
    "x86_64": {
        "libp2p_peer_bind": ("4881ece8000000", 0x6a8,
            "4889e8 492b8730050000 4c29f8 31d2 b9b8000000 48f7f1 4889442420 4c89ff 488d742420 488d542428",
            "48837c242804 7322 488b442420 48894310"),
    },
}


def check_callers(runner, target, isa, leaf, nm, listing):
    expected = {}
    positions = {address: index for index, (address, _, _) in enumerate(listing)}
    for owner, (allocation, offset, prefix, suffix) in CALLERS[isa].items():
        base = linked_address(runner, target, 1, nm, owner)
        alloc_index = positions[base] + (6 if isa == "x86_64" else 0)
        if listing[alloc_index][1] != allocation:
            raise ValueError(f"{runner}: {owner} changed stack allocation")
        expected[base + offset] = (owner, offset, prefix.split(), suffix.split())

    calls = []
    for index, (address, _, operation) in enumerate(listing):
        branch = re.match(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?: |$)", operation)
        if not branch or int(branch[1], 16) != leaf:
            continue
        if address not in expected:
            raise ValueError(f"{runner}: unexpected peer connection count call at {address:#x}")
        owner, offset, prefix, suffix = expected.pop(address)
        before = [row[1] for row in listing[index - len(prefix):index]]
        after = [row[1] for row in listing[index + 1:index + 1 + len(suffix)]]
        if before != prefix or after != suffix:
            raise ValueError(f"{runner}: {owner}+{offset} changed argument or result bytes")
        calls.append({"caller": owner, "offset": offset,
                      "setup": before, "continuation": after})
    if expected:
        raise ValueError(f"{runner}: missing peer connection count call edges {sorted(expected)}")
    return calls


# Intel syntax normalized to offsets within the linked symbol.
X86_DECODE = (
    (0, 7, "mov rax, qword ptr [rdi + 0x510]"),
    (7, 7, "mov rcx, qword ptr [rdi + 0x518]"),
    (14, 3, "mov r8, qword ptr [rsi]"),
    (17, 3, "xor r9d, r9d"),
    (20, 3, "test rcx, rcx"),
    (23, 2, "je +53"),
    (25, 5, "cmp dword ptr [rdi + rax + 0x4], 0x6"),
    (30, 2, "jne +42"),
    (32, 5, "cmp r8, qword ptr [rdi + rax + 0x10]"),
    (37, 2, "jne +42"),
    (39, 3, "inc r9"),
    (42, 6, "add rax, 0x690"),
    (48, 3, "dec rcx"),
    (51, 2, "jmp +20"),
    (53, 3, "mov qword ptr [rdx], r9"),
    (56, 2, "xor eax, eax"),
    (58, 1, "ret"),
)


def check_x86(listing, leaf, size):
    decoded = []
    for address, encoding, op in listing:
        if not leaf <= address < leaf + size:
            continue
        branch = re.match(r"^(jne|je|jmp) (0x[0-9a-f]+)(?: |$)", op)
        if branch:
            op = f"{branch[1]} +{int(branch[2], 16) - leaf}"
        op = op.split(" #", 1)[0].split(" ;", 1)[0].strip()
        decoded.append((address - leaf, len(encoding) // 2, op))
    if tuple(decoded) != X86_DECODE:
        raise ValueError(f"x86 peer connection count decode differs: {decoded}")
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
        raise ValueError("expected three checked peer connection count instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: peer connection count image differs at {leaf:#x}")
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
