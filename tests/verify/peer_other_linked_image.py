#!/usr/bin/env python3
"""Compare linked peer connection search instructions and original caller setup and continuations with the reviewed images."""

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
LEAF = "libp2p_peer_other"
# Each sequence binds stack allocation, excluded-slot production, call setup,
# outcome load, zero test and native-address reconstruction to the linked code.
CALLERS = {
    "arm64": {
        "libp2p_conn_teardown": ("a9af7bfd", 440,
            "cb1b026c a90633f5 aa1b03e0 910183e1 9101c3e2",
            "f9403be0 b40002a0 8b000360"),
        "libp2p_on_disconnect": ("a9b87bfd", 136,
            "f9428b6a 8b0a036a d280d20b 9b0b292b cb1b016c a90633f4 aa1b03e0 910183e1 9101c3e2",
            "f9403be0 b40000a0 8b000360"),
        "libp2p_peer_bind": ("a9ae7bfd", 344,
            "cb1b02ac a90633f6 aa1b03e0 910183e1 9101c3e2",
            "f9403be0 b40000a0 8b000360"),
    },
    "riscv64": {
        "libp2p_conn_teardown": ("712d", 438,
            "41948e33 f8ce fcf2 8566 188c 0110",
            "650a c929 9566"),
        "libp2p_on_disconnect": ("7175", 106,
            "0084b283 510cb303 9366 69000393 027282b3 005303b3 41938e33 f8ca fcf2 8566 188c 0110",
            "650a c511 9566"),
        "libp2p_peer_bind": ("7169", 282,
            "41998e33 f8d2 fcf2 8566 188c 0110",
            "650a c511 9566"),
    },
    "x86_64": {
        "libp2p_conn_teardown": ("4881ecd8000000", 517,
            "4889d8 4c29f8 4c89642420 4889442428 4c89ff 488d742420 488d542430",
            "488b442430 4885c0 7458 4c01f8"),
        "libp2p_on_disconnect": ("4883ec38", 139,
            "4869730890060000 4903b710050000 4c01fe 4889f0 4c29f8 48896c2420 4889442428 4c89ff 488d742420 488d542430",
            "488b442430 4885c0 7412 4c01f8"),
        "libp2p_peer_bind": ("4881ece8000000", 457,
            "4c89e0 4c29f8 4c896c2420 4889442428 4c89ff 488d742420 488d542430",
            "488b442430 4885c0 7412 4c01f8"),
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
            raise ValueError(f"{runner}: unexpected peer connection search call at {address:#x}")
        owner, offset, prefix, suffix = expected.pop(address)
        before = [row[1] for row in listing[index - len(prefix):index]]
        after = [row[1] for row in listing[index + 1:index + 1 + len(suffix)]]
        if before != prefix or after != suffix:
            raise ValueError(f"{runner}: {owner}+{offset} changed argument or result bytes")
        calls.append({"caller": owner, "offset": offset,
                      "setup": before, "continuation": after})
    if expected:
        raise ValueError(f"{runner}: missing peer connection search call edges {sorted(expected)}")
    return calls


# Intel syntax normalized to offsets within the linked symbol.
X86_DECODE = (
    (0, 7, "mov rax, qword ptr [rdi + 0x510]"),
    (7, 7, "mov rcx, qword ptr [rdi + 0x518]"),
    (14, 3, "mov r8, qword ptr [rsi]"),
    (17, 4, "mov r9, qword ptr [rsi + 0x8]"),
    (21, 3, "test rcx, rcx"),
    (24, 2, "je +58"),
    (26, 3, "cmp rax, r9"),
    (29, 2, "je +47"),
    (31, 5, "cmp dword ptr [rdi + rax + 0x4], 0x6"),
    (36, 2, "jne +47"),
    (38, 5, "cmp r8, qword ptr [rdi + rax + 0x10]"),
    (43, 2, "jne +47"),
    (45, 2, "jmp +60"),
    (47, 6, "add rax, 0x690"),
    (53, 3, "dec rcx"),
    (56, 2, "jmp +21"),
    (58, 2, "xor eax, eax"),
    (60, 3, "mov qword ptr [rdx], rax"),
    (63, 2, "xor eax, eax"),
    (65, 1, "ret"),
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
        raise ValueError(f"x86 peer connection search decode differs: {decoded}")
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
        raise ValueError("expected three checked peer connection search instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: peer connection search image differs at {leaf:#x}")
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
