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
        "libp2p_rpc_sub": (584, 32, "4881ec48020000", (380, 724)),
        "libp2p_rpc_msg": (584, 112, "4881ec48020000", (326,)),
        "libp2p_rpc_partial": (616, 144, "4881ec68020000", (518,)),
        "libp2p_ctl_graft": (408, 64, "4881ec98010000", (214,)),
        "libp2p_ctl_prune": (376, 32, "4881ec78010000", (278,)),
        "libp2p_subscribe": (584, 32, "4881ec48020000", (287,)),
        "libp2p_on_unsubscribe": (376, 32, "4881ec78010000", (197,)),
        "libp2p_on_publish": (584, 64, "4881ec48020000", (364,)),
        "libp2p_on_partial_peers": (584, 96, "4881ec48020000", (208,)),
        "libp2p_on_partial_send": (360, 32, "4881ec68010000", (300,)),
        "libp2p_on_partial_score": (344, 32, "4881ec58010000", (255,)),
    },
    "arm64": {
        "libp2p_rpc_sub": (608, 96, "a9ba7bfd", (368, 676)),
        "libp2p_rpc_msg": (736, 176, "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10a03ff", (312,)),
        "libp2p_rpc_partial": (768, 208, "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10a83ff", (412,)),
        "libp2p_ctl_graft": (464, 128, "a9a37bfd", (216,)),
        "libp2p_ctl_prune": (432, 96, "a9a57bfd", (300,)),
        "libp2p_subscribe": (608, 96, "a9ba7bfd", (292,)),
        "libp2p_on_unsubscribe": (432, 96, "a9a57bfd", (200,)),
        "libp2p_on_publish": (608, 128, "a9ba7bfd", (360,)),
        "libp2p_on_partial_peers": (608, 160, "a9ba7bfd", (212,)),
        "libp2p_on_partial_send": (416, 96, "a9a67bfd", (288,)),
        "libp2p_on_partial_score": (400, 96, "a9a77bfd", (252,)),
    },
    "riscv64": {
        "libp2p_rpc_sub": (656, 112, "d7010113", (276, 512)),
        "libp2p_rpc_msg": (656, 192, "d7010113", (234,)),
        "libp2p_rpc_partial": (688, 224, "d5010113", (312,)),
        "libp2p_ctl_graft": (480, 144, "7105", (166,)),
        "libp2p_ctl_prune": (448, 112, "7121", (218,)),
        "libp2p_subscribe": (656, 112, "d7010113", (246,)),
        "libp2p_on_unsubscribe": (448, 112, "7121", (160,)),
        "libp2p_on_publish": (656, 144, "d7010113", (274,)),
        "libp2p_on_partial_peers": (656, 176, "d7010113", (174,)),
        "libp2p_on_partial_send": (432, 112, "7161", (216,)),
        "libp2p_on_partial_score": (416, 112, "7125", (184,)),
    },
}


def check_callers(runner, target, isa, leaf, nm, listing):
    expected = {}
    positions = {address: index for index, (address, _, _) in enumerate(listing)}
    for owner, (extent, slot, allocation, edges) in CALLERS[isa].items():
        base = linked_address(runner, target, 1, nm, owner)
        alloc_index = positions[base] + (6 if isa == "x86_64" else 0)
        if [r[1] for r in listing[alloc_index:alloc_index + len(allocation.split())]] != allocation.split() or slot % 8 or slot + 16 > extent:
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
