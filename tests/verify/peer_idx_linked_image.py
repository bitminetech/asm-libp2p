#!/usr/bin/env python3
"""Compare linked PeerIdx instructions and portable caller frames with the reviewed images."""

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
LEAF = "libp2p_peer_idx"
X86 = (
    (0, 3, 'mov rax, qword ptr [rsi]'),
    (3, 7, 'sub rax, qword ptr [rdi + 0x530]'),
    (10, 10, 'movabs rcx, 0x3a6f4de9c'),
    (20, 4, 'imul rax, rcx'),
    (24, 4, 'shr rax, 0x5'),
    (28, 2, 'mov eax, eax'),
    (30, 3, 'mov qword ptr [rdx], rax'),
    (33, 2, 'xor eax, eax'),
    (35, 1, 'ret'),
)

# Exact portable argument setup and result retrieval by input stack slot.
FRAMES = {
    "x86_64": {
        32: ("4c29ff 48897c2420 4c89ff 488d742420 488d542428", "488b442428"),
        48: ("4c29ff 48897c2430 4c89ff 488d742430 488d542438", "488b442438"),
    },
    "arm64": {
        96: ("cb1b0000 f90033e0 aa1b03e0 910183e1 9101a3e2", "f94037e0"),
        112: ("cb1b0000 f9003be0 aa1b03e0 9101c3e1 9101e3e2", "f9403fe0"),
    },
    "riscv64": {
        112: ("41950533 f8aa 8566 188c 18b0", "7566"),
        128: ("41950533 e12a 8566 010c 0130", "652a"),
    },
}

# Owner frame extent, input slot, allocation encoding and resolved call offsets.
CALLERS = {
    "x86_64": {
        "libp2p_gossip_peer_up": (88, 32, "4883ec58", (60,)),
        "libp2p_gossip_peer_down": (104, 32, "4883ec68", (38,)),
        "libp2p_on_partial_send": (56, 32, "4883ec38", (90,)),
        "libp2p_on_partial_score": (56, 32, "4883ec38", (55,)),
        "libp2p_score": (104, 48, "4883ec68", (62,)),
    },
    "arm64": {
        "libp2p_gossip_peer_up": (144, 96, "a9b77bfd", (60,)),
        "libp2p_gossip_peer_down": (160, 96, "a9b67bfd", (52,)),
        "libp2p_on_partial_send": (112, 96, "a9b97bfd", (88,)),
        "libp2p_on_partial_score": (112, 96, "a9b97bfd", (64,)),
        "libp2p_score": (160, 112, "a9b67bfd", (64,)),
    },
    "riscv64": {
        "libp2p_gossip_peer_up": (160, 112, "7135", (50,)),
        "libp2p_gossip_peer_down": (176, 112, "7171", (42,)),
        "libp2p_on_partial_send": (128, 112, "7119", (72,)),
        "libp2p_on_partial_score": (128, 112, "7119", (50,)),
        "libp2p_score": (176, 128, "7171", (54,)),
    },
}


# Peer migrates first in these handlers. The adjacent portable lookup
# sequences and the lifetime of their reused slots are checked independently.
PEER_MIGRATED_EDGES = {
    "x86_64": {"libp2p_on_partial_send": (124,), "libp2p_on_partial_score": (89,)},
    "arm64": {"libp2p_on_partial_send": (120,), "libp2p_on_partial_score": (96,)},
    "riscv64": {"libp2p_on_partial_send": (86,), "libp2p_on_partial_score": (64,)},
}


def check_callers(runner, target, isa, leaf, nm, listing):
    expected = {}
    positions = {address: index for index, (address, _, _) in enumerate(listing)}
    for owner, (extent, slot, allocation, edges) in CALLERS[isa].items():
        if (ROOT / "lean/Reference/Peer.lean").is_file():
            edges = PEER_MIGRATED_EDGES[isa].get(owner, edges)
        base = linked_address(runner, target, 1, nm, owner)
        alloc_index = positions[base] + (6 if isa == "x86_64" else 0)
        if listing[alloc_index][1] != allocation or slot % 8 or slot + 16 > extent:
            raise ValueError(f"{runner}: {owner} has a different stack allocation")
        for offset in edges:
            expected[base + offset] = (owner, offset, extent, slot)
    calls = []
    for index, (address, _, operation) in enumerate(listing):
        branch = re.match(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?: |$)", operation)
        if not branch or int(branch[1], 16) != leaf:
            continue
        if address not in expected:
            raise ValueError(f"{runner}: unexpected PeerIdx call at {address:#x}")
        owner, offset, extent, slot = expected.pop(address)
        prefix, suffix = (part.split() for part in FRAMES[isa][slot])
        before = [row[1] for row in listing[index - len(prefix):index]]
        after = [row[1] for row in listing[index + 1:index + 1 + len(suffix)]]
        if before != prefix or after != suffix:
            raise ValueError(f"{runner}: {owner}+{offset} has different argument or result bytes")
        calls.append({"caller": owner, "offset": offset, "frame": extent, "offset_slot": slot,
                      "output_slot": slot + 8, "setup": before, "result": after})
    if expected:
        raise ValueError(f"{runner}: missing PeerIdx call edges {sorted(expected)}")
    return calls


def check_x86(listing, leaf, size):
    decoded = []
    for address, raw, op in listing:
        if not leaf <= address < leaf + size:
            continue
        decoded.append((address - leaf, len(raw) // 2, op))
    if tuple(decoded) != X86:
        raise ValueError(f"x86 PeerIdx decode differs: {decoded}")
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
        raise ValueError("expected three checked PeerIdx instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: PeerIdx image differs at {leaf:#x}")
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
