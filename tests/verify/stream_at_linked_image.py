#!/usr/bin/env python3
"""Compare linked StreamAt instructions and portable caller frames with the reviewed images."""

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
LEAF = "libp2p_stream_at"
X86 = (
    (0, 7, "imul rax, qword ptr [rsi], 0x170"),
    (7, 7, "add rax, qword ptr [rdi + 0x520]"),
    (14, 3, "mov qword ptr [rdx], rax"),
    (17, 2, "xor eax, eax"),
    (19, 1, "ret"),
)

# Reviewed per-ISA encodings of the portable argument setup and offset
# reconstruction, excluding the resolved call itself.
FRAMES = {
    "x86_64": (
        ("48897c2420 4889742430 4889542438 4c89ff 488d742420 488d542428", "488b442428 488b7c2420 488b742430 488b542438 4c01f8"),
        ("48897c2470 4889b42480000000 4889942488000000 4c89ff 488d742470 488d542478", "488b442478 488b7c2470 488bb42480000000 488b942488000000 4c01f8"),
    ),
    "arm64": (
        ("f90033e0 f9003be3 aa1b03e0 910183e1 9101a3e2", "f94037e0 f9403be3 8b000360"),
        ("f9005be0 f90063e3 aa1b03e0 9102c3e1 9102e3e2", "f9405fe0 f94063e3 8b000360"),
    ),
    "riscv64": (
        ("f8aa e136 8566 188c 18b0", "7566 668a 9566"),
        ("e1aa e9b6 8566 018c 01b0", "652e 66ce 9566"),
    ),
}

# Owner frame extent, index slot, allocation, extra ARM64 allocation and edges.
CALLERS = {
    "x86_64": {
        "libp2p_stream_new": (72, 32, "4883ec48", None, ((262, 0),)),
        "libp2p_stream_free": (72, 32, "4883ec48", None, ((169, 0), (247, 0))),
        "libp2p_mux_data": (72, 32, "4883ec48", None, ((88, 0),)),
        "libp2p_mux_end_frame": (72, 32, "4883ec48", None, ((69, 0),)),
        "libp2p_mux_find": (72, 32, "4883ec48", None, ((67, 0),)),
        "libp2p_mux_gather": (152, 112, "4881ec98000000", None, ((573, 1),)),
        "libp2p_conn_pending": (72, 32, "4883ec48", None, ((85, 0),)),
        "libp2p_gs_push": (72, 32, "4883ec48", None, ((72, 0),)),
        "libp2p_quic_gather": (232, 32, "4881ece8000000", None, ((1029, 0),)),
    },
    "arm64": {
        "libp2p_stream_new": (128, 96, "a9b87bfd", None, ((260, 0),)),
        "libp2p_stream_free": (128, 96, "a9b87bfd", None, ((144, 0), (204, 0))),
        "libp2p_mux_data": (128, 96, "a9b87bfd", None, ((92, 0),)),
        "libp2p_mux_end_frame": (128, 96, "a9b87bfd", None, ((76, 0),)),
        "libp2p_mux_find": (128, 96, "a9b87bfd", None, ((76, 0),)),
        "libp2p_mux_gather": (208, 176, "a9b87bfd", 'd10143ff', ((492, 1),)),
        "libp2p_conn_pending": (128, 96, "a9b87bfd", None, ((88, 0),)),
        "libp2p_gs_push": (128, 96, "a9b87bfd", None, ((76, 0),)),
        "libp2p_quic_gather": (288, 96, "a9ae7bfd", None, ((852, 0),)),
    },
    "riscv64": {
        "libp2p_stream_new": (144, 112, "7175", None, ((188, 0),)),
        "libp2p_stream_free": (144, 112, "7175", None, ((100, 0), (138, 0))),
        "libp2p_mux_data": (144, 112, "7175", None, ((74, 0),)),
        "libp2p_mux_end_frame": (144, 112, "7175", None, ((56, 0),)),
        "libp2p_mux_find": (144, 112, "7175", None, ((56, 0),)),
        "libp2p_mux_gather": (224, 192, "7115", None, ((548, 1),)),
        "libp2p_conn_pending": (144, 112, "7175", None, ((70, 0),)),
        "libp2p_gs_push": (144, 112, "7175", None, ((54, 0),)),
        "libp2p_quic_gather": (304, 112, "7169", None, ((566, 0),)),
    },
}


def check_callers(runner, target, isa, leaf, nm, listing):
    expected = {}
    positions = {address: index for index, (address, _, _) in enumerate(listing)}
    for owner, (extent, slot, allocation, extra, edges) in CALLERS[isa].items():
        base = linked_address(runner, target, 1, nm, owner)
        alloc_index = positions[base] + (6 if isa == "x86_64" else 0)
        if listing[alloc_index][1] != allocation or slot % 8 or slot + 32 > extent:
            raise ValueError(f"{runner}: {owner} has a different stack allocation")
        if extra is not None and listing[positions[base] + 7][1] != extra:
            raise ValueError(f"{runner}: {owner} has a different extra stack allocation")
        for offset, frame in edges:
            expected[base + offset] = (owner, offset, frame, extent, slot)
    calls = []
    for index, (address, _, operation) in enumerate(listing):
        branch = re.match(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?: |$)", operation)
        if not branch or int(branch[1], 16) != leaf:
            continue
        if address not in expected:
            raise ValueError(f"{runner}: unexpected StreamAt call at {address:#x}")
        owner, offset, frame, extent, slot = expected.pop(address)
        prefix, suffix = (part.split() for part in FRAMES[isa][frame])
        before = [row[1] for row in listing[index - len(prefix):index]]
        after = [row[1] for row in listing[index + 1:index + 1 + len(suffix)]]
        if before != prefix or after != suffix:
            raise ValueError(f"{runner}: {owner}+{offset} has different argument or result bytes")
        calls.append({"caller": owner, "offset": offset, "frame": extent, "index_slot": slot,
                      "output_slot": slot + 8, "setup": before, "result": after})
    if expected:
        raise ValueError(f"{runner}: missing StreamAt call edges {sorted(expected)}")
    return calls


def check_x86(listing, leaf, size):
    decoded = []
    for address, raw, op in listing:
        if not leaf <= address < leaf + size:
            continue
        decoded.append((address - leaf, len(raw) // 2, op))
    if tuple(decoded) != X86:
        raise ValueError(f"x86 StreamAt decode differs: {decoded}")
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
        raise ValueError("expected three checked StreamAt instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: StreamAt image differs at {leaf:#x}")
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
