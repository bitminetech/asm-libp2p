#!/usr/bin/env python3
"""Compare linked StreamIndex instructions and portable caller frames with the reviewed images."""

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
LEAF = "libp2p_stream_index"
X86 = (
    (0, 3, 'mov rax, qword ptr [rsi]'),
    (3, 7, 'sub rax, qword ptr [rdi + 0x520]'),
    (10, 10, 'movabs rcx, 0x1d37a6f4e'),
    (20, 4, 'imul rax, rcx'),
    (24, 4, 'shr rax, 0x5'),
    (28, 2, 'mov eax, eax'),
    (30, 3, 'mov qword ptr [rdx], rax'),
    (33, 2, 'xor eax, eax'),
    (35, 1, 'ret'),
)

# Exact portable argument setup and result retrieval at each call.
FRAMES = {
    "x86_64": (
        ("4c29ff 48897c2420 4c89ff 488d742420 488d542428", "488b442428"),
        ("48893c24 4889742408 488d542410", "488b3c24 488b442408 488b00"),
        ("488b7c2420 488d742468 488d542470", "488b7c2420 4c8b442430 4901f8 488b4c2470 49894850"),
        ('e97f020000 4983f800 0f8475020000 488b7c2410 488d742458 488d542460', '488b7c2410 4c8b442430 4901f8 488b4c2460 498988b8050000 488b742438'),
        ('4c8b4c2458 4983f9ff 0f8449030000 488b7c2410 4c8b442430 4901f8 4c8b542470 4d8990c8050000 4983f900 0f8443020000 488d742458 488d542460', '488b7c2410 4c8b442430 4901f8 488b4c2460 498988b8050000 4c8b4c2458'),
    ),
    "arm64": (
        ("cb1b0000 f90033e0 aa1b03e0 910183e1 9101a3e2", "f94037e0"),
        ("a90107e0 910083e2", "a94107e0 f9400029"),
        ("f9400be0 910163e1 910183e2", "f9400be0 f94013e4 8b000084 f94033e3 f9002883"),
        ('1400007d f100009f 54000f60 f9400be0 910163e1 910183e2', 'f9400be0 f9401be4 8b000084 f94033e3 f902dc83 f9401fe1'),
        ('f9402fe5 b10004bf 54001560 f9400be0 f9401be4 8b000084 f9403be6 f902e486 f10000bf 54000e60 910163e1 910183e2', 'f9400be0 f9401be4 8b000084 f94033e3 f902dc83 f9402fe5'),
    ),
    "riscv64": (
        ("41950533 f8aa 8566 188c 18b0", "7566"),
        ("e42a e82e 0830", "6522 65c2 0005b283"),
        ("01013503 05810593 06010613", "01013503 02013703 00a70733 06013683 04d73823"),
        ('1e80006f 1e070263 01013503 05810593 06010613', '01013503 03013703 00a70733 06013683 5ad73c23 03813583'),
        ('05813783 fff00293 28578663 01013503 03013703 00a70733 07013803 5d073423 1a078e63 05810593 06010613', '01013503 03013703 00a70733 06013683 5ad73c23 05813783'),
    ),
}

# Owner frame extent, input slot, allocation encoding and resolved call edge.
CALLERS = {
    "x86_64": {
        "libp2p_yamux_frame": (264, 88, '4881ec08010000', (433, 4)),
        "libp2p_mplex_frame": (264, 88, '4881ec08010000', (353, 3)),
        "libp2p_gossip_peer_up": (136, 104, "4881ec88000000", (287, 2)),
        "libp2p_gossip_in_ready": (72, 32, "4883ec48", (38, 0)),
    },
    "arm64": {
        "libp2p_yamux_frame": (256, 88, 'a9b07bfd', (376, 4)),
        "libp2p_mplex_frame": (256, 88, 'a9b07bfd', (292, 3)),
        "libp2p_gossip_peer_up": (112, 88, "a9b97bfd", (224, 2)),
        "libp2p_gossip_in_ready": (128, 96, "a9b87bfd", (52, 0)),
    },
    "riscv64": {
        "libp2p_yamux_frame": (256, 88, 'f0010113', (364, 4)),
        "libp2p_mplex_frame": (256, 88, 'f0010113', (268, 3)),
        "libp2p_gossip_peer_up": (112, 88, "f9010113", (224, 2)),
        "libp2p_gossip_in_ready": (144, 112, "7175", (42, 0)),
    },
}


GOSSIP_IN_READY = {
    "x86_64": (40, 8, "4883ec28", (18, 1)),
    "arm64": (64, 24, "a9bc7bfd", (16, 1)),
    "riscv64": (48, 16, "7179", (10, 1)),
}


def check_callers(runner, target, isa, leaf, nm, listing):
    expected = {}
    positions = {address: index for index, (address, _, _) in enumerate(listing)}
    for owner, (extent, slot, allocation, edge) in CALLERS[isa].items():
        base = linked_address(runner, target, 1, nm, owner)
        portable_ready = (owner == "libp2p_gossip_in_ready"
                          and listing[positions[base]][1] == GOSSIP_IN_READY[isa][2])
        if portable_ready:
            extent, slot, allocation, edge = GOSSIP_IN_READY[isa]
        alloc_index = positions[base] + (6 if isa == "x86_64" and not portable_ready and owner not in ("libp2p_gossip_peer_up", "libp2p_mplex_frame", "libp2p_yamux_frame") else 0)
        if listing[alloc_index][1] != allocation or slot % 8 or slot + 16 > extent:
            raise ValueError(f"{runner}: {owner} has a different stack allocation")
        offset, frame = edge
        expected[base + offset] = (owner, offset, frame, extent, slot)
    calls = []
    for index, (address, _, operation) in enumerate(listing):
        branch = re.match(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?: |$)", operation)
        if not branch or int(branch[1], 16) != leaf:
            continue
        if address not in expected:
            raise ValueError(f"{runner}: unexpected StreamIndex call at {address:#x}")
        owner, offset, frame, extent, slot = expected.pop(address)
        prefix, suffix = (part.split() for part in FRAMES[isa][frame])
        before = [row[1] for row in listing[index - len(prefix):index]]
        after = [row[1] for row in listing[index + 1:index + 1 + len(suffix)]]
        if before != prefix or after != suffix:
            raise ValueError(f"{runner}: {owner}+{offset} has different argument or result bytes")
        input_slot_key = "saved_input_pointer_slot" if frame == 1 else "offset_slot"
        calls.append({"caller": owner, "offset": offset, "frame": extent, input_slot_key: slot,
                      "output_slot": slot + 8, "setup": before, "result": after})
    if expected:
        raise ValueError(f"{runner}: missing StreamIndex call edges {sorted(expected)}")
    return calls


def check_x86(listing, leaf, size):
    decoded = []
    for address, raw, op in listing:
        if not leaf <= address < leaf + size:
            continue
        decoded.append((address - leaf, len(raw) // 2, op))
    if tuple(decoded) != X86:
        raise ValueError(f"x86 StreamIndex decode differs: {decoded}")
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
        raise ValueError("expected three checked StreamIndex instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: StreamIndex image differs at {leaf:#x}")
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
