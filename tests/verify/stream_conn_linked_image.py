#!/usr/bin/env python3
"""Compare linked stream connection instructions and portable caller frames with the reviewed images."""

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
LEAF = "libp2p_stream_conn"
X86 = ((0, 3, 'mov rax, qword ptr [rsi]'),
 (3, 4, 'lea rax, [rdi + rax]'),
 (7, 8, 'imul rax, qword ptr [rax + 0x8], 0x690'),
 (15, 7, 'add rax, qword ptr [rdi + 0x510]'),
 (22, 3, 'mov qword ptr [rdx], rax'),
 (25, 2, 'xor eax, eax'),
 (27, 1, 'ret'))

# Portable frame setup and native result reconstruction.
FRAMES = {'arm64': {96: ('cb1b0000 f90033e0 aa1b03e0 910183e1 9101a3e2', 'f94037e0 8b000360'),
           272: ('cb1b0000 f9008be0 aa1b03e0 910443e1 910463e2', 'f9408fe0 8b000360')},
 'x86_64': {32: ('4c29ff 48897c2420 4889742430 4889542438 4c89ff 488d742420 488d542428',
                 '488b442428 488b7c2420 4a8d3c3f 488b742430 488b542438 4c01f8'),
            176: ('4c29ff 4889bc24b0000000 4889b424c0000000 48899424c8000000 4c89ff 488db424b0000000 '
                  '488d9424b8000000',
                  '488b8424b8000000 488bbc24b0000000 4a8d3c3f 488bb424c0000000 488b9424c8000000 4c01f8')},
 'riscv64': {112: ('41950533 f8aa 8566 188c 18b0', '7566 9566'),
             288: ('41950533 f22a 8566 120c 1230', '7532 9566')}}

# Allocation sizes, input slots, prologues and original resolved edge offsets.
CALLERS = {'arm64': {'libp2p_stream_free': (128, 96, 'a9b87bfd', (52,)),
           'libp2p_identify': (304, 272, 'a9b27bfd', (88,)),
           'libp2p_q_opened': (128, 96, 'a9b87bfd', (84,))},
 'x86_64': {'libp2p_stream_free': (72, 32, '4883ec48', (48,)),
            'libp2p_identify': (216, 176, '4881ecd8000000', (105,)),
            'libp2p_q_opened': (72, 32, '4883ec48', (96,))},
 'riscv64': {'libp2p_stream_free': (144, 112, '7175', (42,)),
             'libp2p_identify': (320, 288, '7129', (70,)),
             'libp2p_q_opened': (144, 112, '7175', (68,))}}


# Stream's portable lookup adds instructions before this checked edge.
# Both calls reuse the same aligned slots in disjoint periods.
OPENED_AFTER_STREAM = {"arm64": 0x74, "x86_64": 0x82, "riscv64": 0x52}


def check_callers(runner, target, isa, leaf, nm, listing):
    expected = {}
    positions = {address: index for index, (address, _, _) in enumerate(listing)}
    for owner, (extent, slot, allocation, edges) in CALLERS[isa].items():
        base = linked_address(runner, target, 1, nm, owner)
        alloc_index = positions[base] + (6 if isa == "x86_64" else 0)
        if listing[alloc_index][1] != allocation or slot % 8 or slot + 32 > extent:
            raise ValueError(f"{runner}: {owner} has a different stack allocation")
        if owner == "libp2p_q_opened" and (ROOT / "lean/Reference/Stream.lean").is_file():
            edges = (OPENED_AFTER_STREAM[isa],)
        for offset in edges:
            expected[base + offset] = (owner, offset, extent, slot)
    calls = []
    for index, (address, _, operation) in enumerate(listing):
        branch = re.match(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?: |$)", operation)
        if not branch or int(branch[1], 16) != leaf:
            continue
        if address not in expected:
            raise ValueError(f"{runner}: unexpected stream connection call at {address:#x}")
        owner, offset, extent, slot = expected.pop(address)
        prefix, suffix = (part.split() for part in FRAMES[isa][slot])
        before = [row[1] for row in listing[index - len(prefix):index]]
        after = [row[1] for row in listing[index + 1:index + 1 + len(suffix)]]
        if before != prefix or after != suffix:
            raise ValueError(f"{runner}: {owner}+{offset} has different argument or result bytes")
        calls.append({"caller": owner, "offset": offset, "frame": extent, "stream_slot": slot,
                      "output_slot": slot + 8, "setup": before, "result": after})
    if expected:
        raise ValueError(f"{runner}: missing stream connection call edges {sorted(expected)}")
    return calls


def check_x86(listing, leaf, size):
    decoded = []
    for address, raw, op in listing:
        if not leaf <= address < leaf + size:
            continue
        decoded.append((address - leaf, len(raw) // 2, op))
    if tuple(decoded) != X86:
        raise ValueError(f"x86 stream connection decode differs: {decoded}")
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
        raise ValueError("expected three checked stream connection instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: stream connection image differs at {leaf:#x}")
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
