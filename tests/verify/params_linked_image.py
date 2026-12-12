#!/usr/bin/env python3
"""Compare linked scoring parameter instructions and portable caller frames with the reviewed images."""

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
LEAF = "libp2p_params"
X86 = ((0, 7, 'imul rax, qword ptr [rsi], 0x1c8'),
 (7, 7, 'add rax, qword ptr [rdi + 0x540]'),
 (14, 4, 'lea rsi, [rdi + rax]'),
 (18, 6, 'add rax, 0x140'),
 (24, 2, 'xor ecx, ecx'),
 (26, 4, 'cmp qword ptr [rsi], 0x0'),
 (30, 4, 'cmove rax, rcx'),
 (34, 8, 'test qword ptr [rsi + 0x8], 0x2'),
 (42, 4, 'cmove rax, rcx'),
 (46, 8, 'cmp qword ptr [rdi + 0x398], 0x0'),
 (54, 4, 'cmove rax, rcx'),
 (58, 3, 'mov qword ptr [rdx], rax'),
 (61, 2, 'xor eax, eax'),
 (63, 1, 'ret'))

# Exact argument producers and guarded result consumers for the original call sites.
FRAMES = {'arm64': {'libp2p_score': ('f90043e0 aa1b03e0 910203e1 910223e2', 'f94047e0 b40007a0 8b000360'),
           'libp2p_score_decay': ('f90043e0 aa1b03e0 910203e1 910223e2', 'f94047e0 b40003a0 8b000360'),
           'libp2p_score_delivery': ('f90033e0 aa1b03e0 910183e1 9101a3e2', 'f94037e0 b40003e0 8b000360'),
           'libp2p_score_duplicate': ('f90033e0 aa1b03e0 910183e1 9101a3e2', 'f94037e0 b4000240 8b000360'),
           'libp2p_score_invalid': ('f90033e0 aa1b03e0 910183e1 9101a3e2', 'f94037e0 b4000260 8b000360'),
           'libp2p_score_mesh_leave': ('f90033e0 aa1b03e0 910183e1 9101a3e2',
                                       'f94037e0 b4000440 8b000360')},
 'riscv64': {'libp2p_score': ('e92a 8566 090c 0930', '656a c565 9566'),
             'libp2p_score_decay': ('e92a 8566 090c 0930', '656a c931 9566'),
             'libp2p_score_delivery': ('f8aa 8566 188c 18b0', '7566 c941 9566'),
             'libp2p_score_duplicate': ('f8aa 8566 188c 18b0', '7566 c90d 9566'),
             'libp2p_score_invalid': ('f8aa 8566 188c 18b0', '7566 c90d 9566'),
             'libp2p_score_mesh_leave': ('f8aa 8566 188c 18b0', '7566 c125 9566')},
 'x86_64': {'libp2p_score': ('48897c2440 4889742450 4889542458 4c89ff 488d742440 488d542448',
                             '488b442448 488b7c2440 488b742450 488b542458 4885c0 0f8421010000 4c01f8'),
            'libp2p_score_decay': ('48897c2440 4889742450 4889542458 4c89ff 488d742440 488d542448',
                                   '488b442448 488b7c2440 488b742450 488b542458 4885c0 0f8493000000 '
                                   '4c01f8'),
            'libp2p_score_delivery': ('48897c2420 4889742430 4889542438 4c89ff 488d742420 488d542428',
                                      '488b442428 488b7c2420 488b742430 488b542438 4885c0 0f84b9000000 '
                                      '4c01f8'),
            'libp2p_score_duplicate': ('48897c2420 4889742430 4889542438 4c89ff 488d742420 488d542428',
                                       '488b442428 488b7c2420 488b742430 488b542438 4885c0 7431 4c01f8'),
            'libp2p_score_invalid': ('48897c2420 4889742430 4889542438 4c89ff 488d742420 488d542428',
                                     '488b442428 488b7c2420 488b742430 488b542438 4885c0 745e 4c01f8'),
            'libp2p_score_mesh_leave': ('48897c2420 4889742430 4889542438 4c89ff 488d742420 488d542428',
                                        '488b442428 488b7c2420 488b742430 488b542438 4885c0 0f8480000000 '
                                        '4c01f8')}}

# Frame allocation, aligned input slot, prologue encoding and resolved call offsets.
CALLERS = {'arm64': {'libp2p_score': (160, 128, 'a9b67bfd', (116,)),
           'libp2p_score_decay': (160, 128, 'a9b67bfd', (132,)),
           'libp2p_score_delivery': (128, 96, 'a9b87bfd', (60,)),
           'libp2p_score_duplicate': (128, 96, 'a9b87bfd', (148,)),
           'libp2p_score_invalid': (128, 96, 'a9b87bfd', (56,)),
           'libp2p_score_mesh_leave': (128, 96, 'a9b87bfd', (56,))},
 'riscv64': {'libp2p_score': (176, 144, '7171', (86,)),
             'libp2p_score_decay': (176, 144, '7171', (90,)),
             'libp2p_score_delivery': (144, 112, '7175', (44,)),
             'libp2p_score_duplicate': (144, 112, '7175', (120,)),
             'libp2p_score_invalid': (144, 112, '7175', (42,)),
             'libp2p_score_mesh_leave': (144, 112, '7175', (42,))},
 'x86_64': {'libp2p_score': (104, 64, '4883ec68', (133,)),
            'libp2p_score_decay': (104, 64, '4883ec68', (148,)),
            'libp2p_score_delivery': (72, 32, '4883ec48', (54,)),
            'libp2p_score_duplicate': (72, 32, '4883ec48', (140,)),
            'libp2p_score_invalid': (72, 32, '4883ec48', (51,)),
            'libp2p_score_mesh_leave': (72, 32, '4883ec48', (51,))}}


def check_callers(runner, target, isa, leaf, nm, listing):
    expected = {}
    positions = {address: index for index, (address, _, _) in enumerate(listing)}
    for owner, (extent, slot, allocation, edges) in CALLERS[isa].items():
        base = linked_address(runner, target, 1, nm, owner)
        alloc_index = positions[base] + (6 if isa == "x86_64" else 0)
        if listing[alloc_index][1] != allocation or slot % 8 or slot + (32 if isa == "x86_64" else 16) > extent:
            raise ValueError(f"{runner}: {owner} has a different stack allocation")
        for offset in edges:
            expected[base + offset] = (owner, offset, extent, slot)
    calls = []
    for index, (address, _, operation) in enumerate(listing):
        branch = re.match(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?: |$)", operation)
        if not branch or int(branch[1], 16) != leaf:
            continue
        if address not in expected:
            raise ValueError(f"{runner}: unexpected scoring parameter call at {address:#x}")
        owner, offset, extent, slot = expected.pop(address)
        prefix, suffix = (part.split() for part in FRAMES[isa][owner])
        before = [row[1] for row in listing[index - len(prefix):index]]
        after = [row[1] for row in listing[index + 1:index + 1 + len(suffix)]]
        if before != prefix or after != suffix:
            raise ValueError(f"{runner}: {owner}+{offset} has different argument or result bytes")
        calls.append({"caller": owner, "offset": offset, "frame": extent, "topic_index_slot": slot,
                      "output_slot": slot + 8, "setup": before, "result": after})
    if expected:
        raise ValueError(f"{runner}: missing scoring parameter call edges {sorted(expected)}")
    return calls


def check_x86(listing, leaf, size):
    decoded = []
    for address, raw, op in listing:
        if not leaf <= address < leaf + size:
            continue
        decoded.append((address - leaf, len(raw) // 2, op))
    if tuple(decoded) != X86:
        raise ValueError(f"x86 scoring parameter decode differs: {decoded}")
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
        raise ValueError("expected three checked scoring parameter instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: scoring parameter image differs at {leaf:#x}")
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
