#!/usr/bin/env python3
"""Compare linked TopicIdx instructions and portable caller frames with the reviewed images."""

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
LEAF = "libp2p_topic_idx"
X86 = (
    (0, 3, 'mov rax, qword ptr [rsi]'),
    (3, 7, 'sub rax, qword ptr [rdi + 0x540]'),
    (10, 10, 'movabs rcx, 0x2e08fb824'),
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
        64: ("4c29ff 48897c2440 4c89ff 488d742440 488d542448", "488b442448"),
        96: ("4c29ff 48897c2460 4c89ff 488d742460 488d542468", "488b442468"),
        112: ("4c29ff 48897c2470 4c89ff 488d742470 488d542478", "488b442478"),
        144: ("4c29ff 4889bc2490000000 4c89ff 488db42490000000 488d942498000000", "488b842498000000"),
    },
    "arm64": {
        96: ("cb1b0000 f90033e0 aa1b03e0 910183e1 9101a3e2", "f94037e0"),
        128: ("cb1b0000 f90043e0 aa1b03e0 910203e1 910223e2", "f94047e0"),
        160: ("cb1b0000 f90053e0 aa1b03e0 910283e1 9102a3e2", "f94057e0"),
        176: ("cb1b0000 f9005be0 aa1b03e0 9102c3e1 9102e3e2", "f9405fe0"),
        208: ("cb1b0000 f9006be0 aa1b03e0 910343e1 910363e2", "f9406fe0"),
    },
    "riscv64": {
        112: ("41950533 f8aa 8566 188c 18b0", "7566"),
        144: ("41950533 e92a 8566 090c 0930", "656a"),
        176: ("41950533 f92a 8566 190c 1930", "756a"),
        192: ("41950533 e1aa 8566 018c 01b0", "652e"),
        224: ("41950533 f1aa 8566 118c 11b0", "752e"),
    },
}

# Owner frame extent, input slot, allocation encoding and resolved call offsets.
CALLERS = {
    "x86_64": {
        "libp2p_rpc_sub": (88, 32, "4883ec58", (251, 447)),
        "libp2p_rpc_msg": (296, 112, "4881ec28010000", (210,)),
        "libp2p_rpc_partial": (328, 144, "4881ec48010000", (402,)),
        "libp2p_ctl_graft": (120, 64, "4883ec78", (104,)),
        "libp2p_ctl_prune": (88, 32, "4883ec58", (171,)),
        "libp2p_subscribe": (88, 32, "4883ec58", (158,)),
        "libp2p_on_unsubscribe": (88, 32, "4883ec58", (90,)),
        "libp2p_on_publish": (248, 64, "4881ecf8000000", (99,)),
        "libp2p_on_partial_peers": (280, 96, "4881ec18010000", (82,)),
        "libp2p_on_partial_send": (56, 32, "4883ec38", (155,)),
        "libp2p_on_partial_score": (56, 32, "4883ec38", (110,)),
    },
    "arm64": {
        "libp2p_rpc_sub": (144, 96, "a9b77bfd", (236, 400)),
        "libp2p_rpc_msg": (352, 176, "a9aa7bfd", (200,)),
        "libp2p_rpc_partial": (384, 208, "a9a87bfd", (300,)),
        "libp2p_ctl_graft": (176, 128, "a9b57bfd", (108,)),
        "libp2p_ctl_prune": (144, 96, "a9b77bfd", (192,)),
        "libp2p_subscribe": (144, 96, "a9b77bfd", (160,)),
        "libp2p_on_unsubscribe": (144, 96, "a9b77bfd", (92,)),
        "libp2p_on_publish": (304, 128, "a9ad7bfd", (92,)),
        "libp2p_on_partial_peers": (336, 160, "a9ab7bfd", (80,)),
        "libp2p_on_partial_send": (112, 96, "a9b97bfd", (148,)),
        "libp2p_on_partial_score": (112, 96, "a9b97bfd", (112,)),
    },
    "riscv64": {
        "libp2p_rpc_sub": (160, 112, "7135", (164, 276)),
        "libp2p_rpc_msg": (368, 192, "7149", (142,)),
        "libp2p_rpc_partial": (400, 224, "7165", (220,)),
        "libp2p_ctl_graft": (192, 144, "7131", (78,)),
        "libp2p_ctl_prune": (160, 112, "7135", (130,)),
        "libp2p_subscribe": (160, 112, "7135", (134,)),
        "libp2p_on_unsubscribe": (160, 112, "7135", (72,)),
        "libp2p_on_publish": (320, 144, "7129", (74,)),
        "libp2p_on_partial_peers": (352, 176, "710d", (62,)),
        "libp2p_on_partial_send": (128, 112, "7119", (114,)),
        "libp2p_on_partial_score": (128, 112, "7119", (82,)),
    },
}


# Peer migrates first in these handlers. The adjacent portable lookup
# sequences and the lifetime of their reused slots are checked independently.
PEER_MIGRATED_EDGES = {
    "x86_64": {"libp2p_on_partial_send": (189,), "libp2p_on_partial_score": (144,)},
    "arm64": {"libp2p_on_partial_send": (180,), "libp2p_on_partial_score": (144,)},
    "riscv64": {"libp2p_on_partial_send": (128,), "libp2p_on_partial_score": (96,)},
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
            raise ValueError(f"{runner}: unexpected TopicIdx call at {address:#x}")
        owner, offset, extent, slot = expected.pop(address)
        prefix, suffix = (part.split() for part in FRAMES[isa][slot])
        before = [row[1] for row in listing[index - len(prefix):index]]
        after = [row[1] for row in listing[index + 1:index + 1 + len(suffix)]]
        if before != prefix or after != suffix:
            raise ValueError(f"{runner}: {owner}+{offset} has different argument or result bytes")
        calls.append({"caller": owner, "offset": offset, "frame": extent, "offset_slot": slot,
                      "output_slot": slot + 8, "setup": before, "result": after})
    if expected:
        raise ValueError(f"{runner}: missing TopicIdx call edges {sorted(expected)}")
    return calls


def check_x86(listing, leaf, size):
    decoded = []
    for address, raw, op in listing:
        if not leaf <= address < leaf + size:
            continue
        decoded.append((address - leaf, len(raw) // 2, op))
    if tuple(decoded) != X86:
        raise ValueError(f"x86 TopicIdx decode differs: {decoded}")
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
        raise ValueError("expected three checked TopicIdx instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: TopicIdx image differs at {leaf:#x}")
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
