#!/usr/bin/env python3
"""Compare linked action room instructions and portable caller frames with the reviewed images."""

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
LEAF = "libp2p_room"
X86 = ((0, 2, 'xor ecx, ecx'),
 (2, 3, 'mov rax, qword ptr [rdi]'),
 (5, 4, 'sub rax, 0x18'),
 (9, 4, 'cmovb rax, rcx'),
 (13, 4, 'sub rax, qword ptr [rdi + 0x10]'),
 (17, 4, 'cmovb rax, rcx'),
 (21, 3, 'sub rax, qword ptr [rsi]'),
 (24, 4, 'cmovb rax, rcx'),
 (28, 3, 'mov qword ptr [rdx], rax'),
 (31, 3, 'mov rax, rcx'),
 (34, 1, 'ret'))

# Exact argument producers and result consumers at the five original call sites.
FRAMES = {'arm64': {'libp2p_drain': ['f9400780 91008381 910183e2', 'f94033e0 f101001f'],
           'libp2p_drain_conn': ['f9400780 91008381 910403e2', 'f94083e0 d1018009'],
           'libp2p_gossip_timers': ['f9400780 91008381 9101c3e2', 'f9403be0 f101001f'],
           'libp2p_quic_actions': ['f9400780 91008381 910183e2', 'f94033e0 eb16001f'],
           'libp2p_step': ['f9400780 91008381 910183e2', 'f94033e0 eb1a001f']},
 'riscv64': {'libp2p_drain': ['008d3503 020d0593 1890', '7546 04000293'],
             'libp2p_drain_conn': ['008d3503 020d0593 0a10', '6552 fa050293'],
             'libp2p_gossip_timers': ['008d3503 020d0593 0110', '650a 04000293'],
             'libp2p_quic_actions': ['008d3503 020d0593 1890', '7546 03456163'],
             'libp2p_step': ['008d3503 020d0593 1890', '7546 01856a63']},
 'x86_64': {'libp2p_drain': ['498b7e08 498d7620 488d542420', '488b442420 4883f840'],
            'libp2p_drain_conn': ['498b7e08 498d7620 488d9424c0000000', '488b8424c0000000 4883e860'],
            'libp2p_gossip_timers': ['498b7e08 498d7620 488d542430', '488b442430 4883f840'],
            'libp2p_quic_actions': ['498b7e08 498d7620 488d542420', '488b442420 4c39e8'],
            'libp2p_step': ['498b7e08 498d7620 488d542420', '488b442420 483b442418']}}

# Stack allocation, owned result slot, allocation instruction and resolved call offsets.
CALLERS = {'arm64': {'libp2p_drain': [112, 96, 'a9b97bfd', [84]],
           'libp2p_drain_conn': [272, 256, 'a9af7bfd', [92]],
           'libp2p_gossip_timers': [128, 112, 'a9b87bfd', [88]],
           'libp2p_quic_actions': [112, 96, 'a9b97bfd', [88]],
           'libp2p_step': [112, 96, 'a9b97bfd', [360]]},
 'riscv64': {'libp2p_drain': [128, 112, '7119', [80]],
             'libp2p_drain_conn': [288, 272, '712d', [70]],
             'libp2p_gossip_timers': [144, 128, '7175', [76]],
             'libp2p_quic_actions': [128, 112, '7119', [74]],
             'libp2p_step': [128, 112, '7119', [264]]},
 'x86_64': {'libp2p_drain': [56, 32, '4883ec38', [79]],
            'libp2p_drain_conn': [216, 192, '4881ecd8000000', [78]],
            'libp2p_gossip_timers': [72, 48, '4883ec48', [79]],
            'libp2p_quic_actions': [56, 32, '4883ec38', [71]],
            'libp2p_step': [56, 32, '4883ec38', [328]]}}


def check_callers(runner, target, isa, leaf, nm, listing):
    expected = {}
    positions = {address: index for index, (address, _, _) in enumerate(listing)}
    for owner, (extent, slot, allocation, edges) in CALLERS[isa].items():
        symbol = "_" + owner if target.startswith("macos-") and owner == "libp2p_step" else owner
        base = linked_address(runner, target, 1, nm, symbol)
        alloc_index = positions[base] + (6 if isa == "x86_64" else 0)
        if listing[alloc_index][1] != allocation or slot % 8 or slot + (16 if isa == "x86_64" else 8) > extent:
            raise ValueError(f"{runner}: {owner} has a different stack allocation")
        for offset in edges:
            expected[base + offset] = (owner, offset, extent, slot)
    calls = []
    for index, (address, _, operation) in enumerate(listing):
        branch = re.match(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?: |$)", operation)
        if not branch or int(branch[1], 16) != leaf:
            continue
        if address not in expected:
            raise ValueError(f"{runner}: unexpected action room call at {address:#x}")
        owner, offset, extent, slot = expected.pop(address)
        prefix, suffix = (part.split() for part in FRAMES[isa][owner])
        before = [row[1] for row in listing[index - len(prefix):index]]
        after = [row[1] for row in listing[index + 1:index + 1 + len(suffix)]]
        if before != prefix or after != suffix:
            raise ValueError(f"{runner}: {owner}+{offset} has different argument or result bytes")
        calls.append({"caller": owner, "offset": offset, "frame": extent, "output_slot": slot, "setup": before, "result": after})
    if expected:
        raise ValueError(f"{runner}: missing action room call edges {sorted(expected)}")
    return calls


def check_x86(listing, leaf, size):
    decoded = []
    for address, raw, op in listing:
        if not leaf <= address < leaf + size:
            continue
        decoded.append((address - leaf, len(raw) // 2, op))
    if tuple(decoded) != X86:
        raise ValueError(f"x86 action room decode differs: {decoded}")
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
        raise ValueError("expected three checked action room instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: action room image differs at {leaf:#x}")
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
