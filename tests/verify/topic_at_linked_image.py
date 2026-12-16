#!/usr/bin/env python3
"""Compare linked TopicAt instructions and portable caller frames with the reviewed images."""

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
LEAF = "libp2p_topic_at"
X86 = (
    (0, 7, "imul rax, qword ptr [rsi], 0x1c8"),
    (7, 7, "add rax, qword ptr [rdi + 0x540]"),
    (14, 3, "mov qword ptr [rdx], rax"),
    (17, 2, "xor eax, eax"),
    (19, 1, "ret"),
)

# Reviewed per-ISA encodings of the portable argument setup and offset
# reconstruction, excluding the resolved call itself.
FRAMES = {
    "x86_64": (
        ("48897c2420 4889742430 4889542438 4c89ff 488d742420 488d542428", "488b442428 488b7c2420 488b742430 488b542438 4c01f8"),
        ("48897c2440 4889742450 4889542458 4c89ff 488d742440 488d542448", "488b442448 488b7c2440 488b742450 488b542458 4c01f8"),
        ("48897c2450 4889742460 4889542468 4c89ff 488d742450 488d542458", "488b442458 488b7c2450 488b742460 488b542468 4c01f8"),
        ("48897c2470 4889b42480000000 4889942488000000 4c89ff 488d742470 488d542478", "488b442478 488b7c2470 488bb42480000000 488b942488000000 4c01f8"),
        ("48897c2430 4889742440 4889542448 4c89ff 488d742430 488d542438", "488b442438 488b7c2430 488b742440 488b542448 4c01f8"),
    ),
    "arm64": (
        ("f90033e0 f9003be3 aa1b03e0 910183e1 9101a3e2", "f94037e0 f9403be3 8b000360"),
        ("f90043e0 f9004be3 aa1b03e0 910203e1 910223e2", "f94047e0 f9404be3 8b000360"),
        ("f9004be0 f90053e3 aa1b03e0 910243e1 910263e2", "f9404fe0 f94053e3 8b000360"),
        ("f9005be0 f90063e3 aa1b03e0 9102c3e1 9102e3e2", "f9405fe0 f94063e3 8b000360"),
        ("f9003be0 f90043e3 aa1b03e0 9101c3e1 9101e3e2", "f9403fe0 f94043e3 8b000360"),
    ),
    "riscv64": (
        ("f8aa e136 8566 188c 18b0", "7566 668a 9566"),
        ("e92a f136 8566 090c 0930", "656a 768a 9566"),
        ("f12a f936 8566 110c 1130", "752a 76ca 9566"),
        ("e1aa e9b6 8566 018c 01b0", "652e 66ce 9566"),
        ("e12a e936 8566 010c 0130", "652a 66ca 9566"),
    ),
}

# Per owner: allocated frame, TopicAt index slot, allocation encoding, and resolved call sites.
CALLERS = {
    "x86_64": {
        "libp2p_gossip_peer_down": (104, 32, "4883ec68", ((114, 0),)),
        "libp2p_prune_to": (120, 32, "4883ec78", ((220, 0),)),
        "libp2p_ctl_iwant": (136, 32, "4881ec88000000", ((436, 0),)),
        "libp2p_mesh_add": (104, 32, "4883ec68", ((119, 0),)),
        "libp2p_mesh_remove": (104, 32, "4883ec68", ((122, 0),)),
        "libp2p_on_validation": (136, 32, "4881ec88000000", ((385, 0),)),
        "libp2p_wants_partial": (72, 32, "4883ec48", ((84, 0),)),
        "libp2p_sends_partial": (72, 32, "4883ec48", ((87, 0),)),
        "libp2p_heartbeat": (104, 32, "4883ec68", ((264, 0),)),
        "libp2p_mesh_maintain": (104, 32, "4883ec68", ((45, 0),)),
        "libp2p_fanout_maintain": (104, 32, "4883ec68", ((45, 0),)),
        "libp2p_emit_gossip": (296, 64, "4881ec28010000", ((48, 1),)),
    },
    "arm64": {
        "libp2p_gossip_peer_down": (160, 96, "a9b67bfd", ((120, 0),)),
        "libp2p_prune_to": (176, 96, "a9b57bfd", ((196, 0),)),
        "libp2p_ctl_iwant": (192, 96, "a9b47bfd", ((388, 0),)),
        "libp2p_mesh_add": (160, 96, "a9b67bfd", ((124, 0),)),
        "libp2p_mesh_remove": (160, 96, "a9b67bfd", ((128, 0),)),
        "libp2p_on_validation": (192, 96, "a9b47bfd", ((328, 0),)),
        "libp2p_wants_partial": (128, 96, "a9b87bfd", ((88, 0),)),
        "libp2p_sends_partial": (128, 96, "a9b87bfd", ((88, 0),)),
        "libp2p_heartbeat": (160, 96, "a9b67bfd", ((228, 0),)),
        "libp2p_mesh_maintain": (160, 96, "a9b67bfd", ((52, 0),)),
        "libp2p_fanout_maintain": (160, 96, "a9b67bfd", ((52, 0),)),
        "libp2p_emit_gossip": (352, 128, "a9aa7bfd", ((52, 1),)),
    },
    "riscv64": {
        "libp2p_gossip_peer_down": (176, 112, "7171", ((82, 0),)),
        "libp2p_prune_to": (192, 112, "7131", ((126, 0),)),
        "libp2p_ctl_iwant": (208, 112, "7155", ((266, 0),)),
        "libp2p_mesh_add": (176, 112, "7171", ((88, 0),)),
        "libp2p_mesh_remove": (176, 112, "7171", ((88, 0),)),
        "libp2p_on_validation": (208, 112, "7155", ((260, 0),)),
        "libp2p_wants_partial": (144, 112, "7175", ((60, 0),)),
        "libp2p_sends_partial": (144, 112, "7175", ((62, 0),)),
        "libp2p_heartbeat": (176, 112, "7171", ((174, 0),)),
        "libp2p_mesh_maintain": (176, 112, "7171", ((40, 0),)),
        "libp2p_fanout_maintain": (176, 112, "7171", ((40, 0),)),
        "libp2p_emit_gossip": (368, 144, "7149", ((40, 1),)),
    },
}


SENDS_PARTIAL = "libp2p_sends_partial"
SENDS_PARTIAL_FRAME = {
    "x86_64": (40, 32, "4883ec28", 46,
        "488b3c24 488b742408 4883c608 488d542420", "488b442420 48030424 488b4008"),
    "arm64": (64, 48, "a9bc7bfd", 36,
        "a94107e0 91002021 9100c3e2", "f9400be3 a94297e4 8b050063 f9400463"),
    "riscv64": (48, 40, "7179", 24,
        "6522 65c2 05a1 1030", "62a2 7322 929a 0082b283"),
}


def check_callers(runner, target, isa, leaf, nm, listing):
    expected = {}
    positions = {address: index for index, (address, _, _) in enumerate(listing)}
    for owner, (extent, slot, allocation, edges) in CALLERS[isa].items():
        base = linked_address(runner, target, 1, nm, owner)
        if owner in (SENDS_PARTIAL, "libp2p_wants_partial"):
            frame_size, result, prologue, offset, prefix, suffix = SENDS_PARTIAL_FRAME[isa]
            if listing[positions[base]][1] == prologue:
                expected[base + offset] = (owner, offset, frame_size, None, result, prefix, suffix)
                continue
        alloc_index = positions[base] + (6 if isa == "x86_64" else 0)
        if listing[alloc_index][1] != allocation or slot % 8 or slot + 32 > extent:
            raise ValueError(f"{runner}: {owner} has a different stack allocation")
        for offset, frame in edges:
            prefix, suffix = FRAMES[isa][frame]
            expected[base + offset] = (owner, offset, extent, slot, slot + 8, prefix, suffix)
    calls = []
    for index, (address, _, operation) in enumerate(listing):
        branch = re.match(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?: |$)", operation)
        if not branch or int(branch[1], 16) != leaf:
            continue
        if address not in expected:
            raise ValueError(f"{runner}: unexpected TopicAt call at {address:#x}")
        owner, offset, extent, slot, result, prefix, suffix = expected.pop(address)
        prefix, suffix = prefix.split(), suffix.split()
        before = [row[1] for row in listing[index - len(prefix):index]]
        after = [row[1] for row in listing[index + 1:index + 1 + len(suffix)]]
        if before != prefix or after != suffix:
            raise ValueError(f"{runner}: {owner}+{offset} has different argument or result bytes")
        calls.append({"caller": owner, "offset": offset, "frame": extent, "index_slot": slot,
                      "output_slot": result, "setup": before, "result": after})
    if expected:
        raise ValueError(f"{runner}: missing TopicAt call edges {sorted(expected)}")
    return calls


def check_x86(listing, leaf, size):
    decoded = []
    for address, raw, op in listing:
        if not leaf <= address < leaf + size:
            continue
        branch = re.match(r"^(jae|jne|je) (0x[0-9a-f]+)(?: |$)", op)
        if branch:
            op = f"{branch[1]} +{int(branch[2], 16) - leaf}"
        decoded.append((address - leaf, len(raw) // 2, op))
    if tuple(decoded) != X86:
        raise ValueError(f"x86 TopicAt decode differs: {decoded}")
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
        raise ValueError("expected three checked TopicAt instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: TopicAt image differs at {leaf:#x}")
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
