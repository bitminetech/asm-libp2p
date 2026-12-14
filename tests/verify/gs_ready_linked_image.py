#!/usr/bin/env python3
"""Compare linked GossipSub readiness instructions and portable caller frames with the reviewed images."""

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
LEAF = "libp2p_gs_ready"
X86 = (
    (0, 2, "xor eax, eax"),
    (2, 4, "cmp dword ptr [rdi + 0x4], 0x1"),
    (6, 2, "jne +26"),
    (8, 8, "test qword ptr [rdi + 0x48], 0x2"),
    (16, 2, "je +26"),
    (18, 5, "cmp qword ptr [rdi + 0x50], -0x1"),
    (23, 3, "setne al"),
    (26, 3, "mov qword ptr [rsi], rax"),
    (29, 2, "xor eax, eax"),
    (31, 1, "ret"),
)

# Frame allocation, extent, output slot, call offset, input/output setup, Boolean consumer.
CALLERS = {
    "arm64": {
        'libp2p_gs_push': ('a9b87bfd', 128, 96, 40, 'a90573fb aa0003f3 aa0103f4 910183e1', 'f94033e0 b4000420'),
        'libp2p_gs_announce': ('a9b97bfd', 112, 96, 60, 'f9429f76 b40001b6 aa1503e0 910183e1', 'f94033e0 b40000a0'),
        'libp2p_candidates': ('a9b57bfd', 176, 112, 132, 'f94043e3 8b000360 aa0003f9 9101c3e1', 'f9403be0 b40004e0'),
        'libp2p_mesh_maintain': ('a9b67bfd', 160, 96, 220, 'f9403be3 8b000360 aa0003f8 910183e1', 'f94033e0 b4000100'),
        'libp2p_fanout_maintain': ('a9b67bfd', 160, 96, 260, 'f9403be3 8b000360 aa0003f7 910183e1', 'f94033e0 b40000a0'),
    },
    "riscv64": {
        'libp2p_gs_push': ('7175', 144, 112, 34, 'f0ee 84aa 892e 188c', '7546 cd29'),
        'libp2p_gs_announce': ('7119', 128, 112, 50, '538cba03 020a0163 854e 188c', '7546 c511'),
        'libp2p_candidates': ('7131', 192, 128, 86, '66ca 9566 8baa 010c', '650a cd35'),
        'libp2p_mesh_maintain': ('7171', 176, 112, 138, '668a 9566 8b2a 188c', '7546 cd19'),
        'libp2p_fanout_maintain': ('7171', 176, 112, 168, '668a 9566 8aaa 188c', '7546 c909'),
    },
    "x86_64": {
        'libp2p_gs_push': ('4883ec48', 72, 32, 25, '4883ec48 4889fb 4889f5 488d742420', '488b442420 4885c0 747d'),
        'libp2p_gs_announce': ('4883ec38', 56, 32, 50, '4d85ed 7431 4c89e7 488d742420', '488b442420 4885c0 740e'),
        'libp2p_candidates': ('4883ec78', 120, 48, 141, '4c01f8 4889442410 4889c7 488d742430', '488b442430 4885c0 0f84bd000000'),
        'libp2p_mesh_maintain': ('4883ec68', 104, 32, 256, '4c01f8 4889442408 4889c7 488d742420', '488b442420 4885c0 742a'),
        'libp2p_fanout_maintain': ('4883ec68', 104, 32, 279, '4c01f8 48890424 4889c7 488d742420', '488b442420 4885c0 741b'),
    },
}


FANOUT_CLEAR_ALLOCATIONS = {
    "x86_64": (4, "4883ec18"), "arm64": (0, "a9bb7bfd"), "riscv64": (0, "7139"),
}
FANOUT_MAINTAIN_OFFSETS = {"arm64": 260, "x86_64": 284, "riscv64": 174}


def check_callers(runner, target, isa, leaf, nm, listing):
    expected = {}
    positions = {address: index for index, (address, _, _) in enumerate(listing)}
    fanout = linked_address(runner, target, 1, nm, "libp2p_fanout_clear_topic")
    alloc_index, opcode = FANOUT_CLEAR_ALLOCATIONS[isa]
    migrated = listing[positions[fanout] + alloc_index][1] == opcode
    for owner, (allocation, extent, slot, offset, prefix, suffix) in CALLERS[isa].items():
        if migrated and owner == "libp2p_fanout_maintain":
            offset = FANOUT_MAINTAIN_OFFSETS[isa]
        base = linked_address(runner, target, 1, nm, owner)
        alloc_index = positions[base] + (6 if isa == "x86_64" else 0)
        if listing[alloc_index][1] != allocation or slot % 8 or slot + 8 > extent:
            raise ValueError(f"{runner}: {owner} changed stack allocation or output extent")
        expected[base + offset] = (owner, offset, extent, slot, prefix.split(), suffix.split())

    calls = []
    for index, (address, _, operation) in enumerate(listing):
        branch = re.match(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?: |$)", operation)
        if not branch or int(branch[1], 16) != leaf:
            continue
        if address not in expected:
            raise ValueError(f"{runner}: unexpected GossipSub readiness call at {address:#x}")
        owner, offset, extent, slot, prefix, suffix = expected.pop(address)
        before = [row[1] for row in listing[index - len(prefix):index]]
        after = [row[1] for row in listing[index + 1:index + 1 + len(suffix)]]
        if before != prefix or after != suffix:
            raise ValueError(f"{runner}: {owner}+{offset} changed argument or result bytes")
        calls.append({"caller": owner, "offset": offset, "frame": extent,
                      "output_slot": slot, "setup": before, "result": after})
    if expected:
        raise ValueError(f"{runner}: missing GossipSub readiness call edges {sorted(expected)}")
    return calls


def check_x86(listing, leaf, size):
    decoded = []
    for address, raw, op in listing:
        if not leaf <= address < leaf + size:
            continue
        branch = re.match(r"^(jne|je) (0x[0-9a-f]+)(?: |$)", op)
        if branch:
            op = f"{branch[1]} +{int(branch[2], 16) - leaf}"
        decoded.append((address - leaf, len(raw) // 2, op))
    if tuple(decoded) != X86:
        raise ValueError(f"x86 GossipSub readiness decode differs: {decoded}")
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
        raise ValueError("expected three checked GossipSub readiness instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: GossipSub readiness image differs at {leaf:#x}")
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
