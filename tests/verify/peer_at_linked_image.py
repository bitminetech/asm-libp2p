#!/usr/bin/env python3
"""Compare linked PeerAt instructions and portable caller frames with the reviewed images."""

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
LEAF = "libp2p_peer_at"
X86 = (
    (0, 7, "imul rax, qword ptr [rsi], 0xb8"),
    (7, 7, "add rax, qword ptr [rdi + 0x530]"),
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
        ("4889442418 488d742418 488d542420", "488b442420 48030424"),
    ),
    "arm64": (
        ("f90033e0 f9003be3 aa1b03e0 910183e1 9101a3e2", "f94037e0 f9403be3 8b000360"),
        ("f90043e0 f9004be3 aa1b03e0 910203e1 910223e2", "f94047e0 f9404be3 8b000360"),
        ("f9004be0 f90053e3 aa1b03e0 910243e1 910263e2", "f9404fe0 f94053e3 8b000360"),
        ("f9005be0 f90063e3 aa1b03e0 9102c3e1 9102e3e2", "f9405fe0 f94063e3 8b000360"),
        ("f9003be0 f90043e3 aa1b03e0 9101c3e1 9101e3e2", "f9403fe0 f94043e3 8b000360"),
        ("f90017e9 9100a3e1 9100c3e2", "f9400be0 f94013e9 f9401bea"),
    ),
    "riscv64": (
        ("f8aa e136 8566 188c 18b0", "7566 668a 9566"),
        ("e92a f136 8566 090c 0930", "656a 768a 9566"),
        ("f12a f936 8566 110c 1130", "752a 76ca 9566"),
        ("e1aa e9b6 8566 018c 01b0", "652e 66ce 9566"),
        ("e12a e936 8566 010c 0130", "652a 66ca 9566"),
        ("f016 100c 1030", "72a2 6322 929a"),
    ),
}

# Per owner: allocated frame, PeerAt index slot, allocation encoding, and resolved call sites.
CALLERS = {
    "x86_64": {
        "libp2p_gs_idontwant": (72, 32, "4883ec48", ((176, 0),)),
        "libp2p_gossip_out_ready": (72, 32, "4883ec48", ((49, 0),)),
        "libp2p_gossip_in_ready": (72, 32, "4883ec48", ((83, 0),)),
        "libp2p_rpc_handle": (72, 32, "4883ec48", ((60, 0),)),
        "libp2p_peer_topic": (264, 64, "4881ec08010000", ((137, 1),)),
        "libp2p_rpc_msg": (584, 80, "4881ec48020000", ((1059, 2),)),
        "libp2p_ctl_extensions": (72, 32, "4883ec48", ((52, 0),)),
        "libp2p_rpc_partial": (616, 112, "4881ec68020000", ((132, 3), (754, 3))),
        "libp2p_prune_to": (104, 32, "4883ec68", ((157, 0),)),
        "libp2p_ctl_graft": (408, 32, "4881ec98010000", ((355, 0), (495, 0))),
        "libp2p_ctl_ihave": (392, 48, "4881ec88010000", ((55, 4),)),
        "libp2p_ctl_iwant": (136, 32, "4881ec88000000", ((55, 0),)),
        "libp2p_ctl_idontwant": (232, 32, "4881ece8000000", ((76, 0),)),
        "libp2p_mesh_add": (104, 32, "4883ec68", ((189, 0),)),
        "libp2p_candidates": (120, 48, "4883ec78", ((100, 4),)),
        "libp2p_on_publish": (248, 32, "4881ecf8000000", ((886, 0),)),
        "libp2p_on_validation": (136, 32, "4881ec88000000", ((594, 0),)),
        "libp2p_on_partial_peers": (280, 64, "4881ec18010000", ((860, 1),)),
        "libp2p_heartbeat": (72, 32, "4883ec48", ((160, 0),)),
        "libp2p_mesh_maintain": (104, 32, "4883ec68", ((215, 0),)),
        "libp2p_fanout_maintain": (104, 32, "4883ec68", ((239, 0),)),
        "libp2p_emit_gossip": (296, 64, "4881ec28010000", ((666, 1), (1251, 1))),
        "libp2p_score_decay": (104, 32, "4883ec68", ((60, 0),)),
    },
    "arm64": {
        "libp2p_gs_idontwant": (128, 96, "a9b87bfd", ((200, 0),)),
        "libp2p_gossip_out_ready": (128, 96, "a9b87bfd", ((56, 0),)),
        "libp2p_gossip_in_ready": (128, 96, "a9b87bfd", ((88, 0),)),
        "libp2p_rpc_handle": (128, 96, "a9b87bfd", ((68, 0),)),
        "libp2p_peer_topic": (320, 128, "a9ac7bfd", ((140, 1),)),
        "libp2p_rpc_msg": (736, 144, "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10a03ff", ((868, 2),)),
        "libp2p_ctl_extensions": (128, 96, "a9b87bfd", ((64, 0),)),
        "libp2p_rpc_partial": (768, 176, "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10a83ff", ((96, 3), (588, 3))),
        "libp2p_prune_to": (160, 96, "a9b67bfd", ((152, 0),)),
        "libp2p_ctl_graft": (464, 96, "a9a37bfd", ((336, 0), (440, 0))),
        "libp2p_ctl_ihave": (448, 112, "a9a47bfd", ((64, 4),)),
        "libp2p_ctl_iwant": (192, 96, "a9b47bfd", ((64, 0),)),
        "libp2p_ctl_idontwant": (288, 96, "a9ae7bfd", ((72, 0),)),
        "libp2p_mesh_add": (160, 96, "a9b67bfd", ((180, 0),)),
        "libp2p_candidates": (176, 112, "a9b57bfd", ((108, 4),)),
        "libp2p_on_publish": (304, 96, "a9ad7bfd", ((756, 0),)),
        "libp2p_on_validation": (192, 96, "a9b47bfd", ((484, 0),)),
        "libp2p_on_partial_peers": (336, 128, "a9ab7bfd", ((676, 1),)),
        "libp2p_heartbeat": (128, 96, "a9b87bfd", ((148, 0),)),
        "libp2p_mesh_maintain": (160, 96, "a9b67bfd", ((196, 0),)),
        "libp2p_fanout_maintain": (160, 96, "a9b67bfd", ((236, 0),)),
        "libp2p_emit_gossip": (352, 128, "a9aa7bfd", ((520, 1), (952, 1))),
        "libp2p_score_decay": (160, 96, "a9b67bfd", ((68, 0),)),
    },
    "riscv64": {
        "libp2p_gs_idontwant": (144, 112, "7175", ((154, 0),)),
        "libp2p_gossip_out_ready": (144, 112, "7175", ((44, 0),)),
        "libp2p_gossip_in_ready": (144, 112, "7175", ((62, 0),)),
        "libp2p_rpc_handle": (144, 112, "7175", ((50, 0),)),
        "libp2p_peer_topic": (336, 144, "714d", ((100, 1),)),
        "libp2p_rpc_msg": (656, 160, "d7010113", ((598, 2),)),
        "libp2p_ctl_extensions": (144, 112, "7175", ((48, 0),)),
        "libp2p_rpc_partial": (688, 192, "d5010113", ((72, 3), (430, 3))),
        "libp2p_prune_to": (176, 112, "7171", ((102, 0),)),
        "libp2p_ctl_graft": (480, 112, "7105", ((240, 0), (322, 0))),
        "libp2p_ctl_ihave": (464, 128, "7145", ((48, 4),)),
        "libp2p_ctl_iwant": (208, 112, "7155", ((48, 0),)),
        "libp2p_ctl_idontwant": (304, 112, "7169", ((56, 0),)),
        "libp2p_mesh_add": (176, 112, "7171", ((122, 0),)),
        "libp2p_candidates": (192, 128, "7131", ((72, 4),)),
        "libp2p_on_publish": (320, 112, "7129", ((512, 0),)),
        "libp2p_on_validation": (208, 112, "7155", ((386, 0),)),
        "libp2p_on_partial_peers": (352, 144, "710d", ((482, 1),)),
        "libp2p_heartbeat": (144, 112, "7175", ((118, 0),)),
        "libp2p_mesh_maintain": (176, 112, "7171", ((124, 0),)),
        "libp2p_fanout_maintain": (176, 112, "7171", ((154, 0),)),
        "libp2p_emit_gossip": (368, 144, "7149", ((426, 1), (702, 1))),
        "libp2p_score_decay": (176, 112, "7171", ((50, 0),)),
    },
}


SEND_PARTIAL_ALLOCATIONS = {"x86_64": "4883ec28", "arm64": "a9bc7bfd", "riscv64": "7179"}
SEND_PARTIAL_RELOCATION = {
    "x86_64": {"libp2p_gs_idontwant": 32, "libp2p_on_partial_peers": 43},
    "arm64": {"libp2p_gs_idontwant": 24, "libp2p_on_partial_peers": 24},
    "riscv64": {"libp2p_gs_idontwant": 12, "libp2p_on_partial_peers": 12},
}


WANTS_PARTIAL_ALLOCATIONS = {"x86_64": "4883ec28", "arm64": "a9bc7bfd", "riscv64": "7179"}
WANTS_PARTIAL_RELOCATION = {
    "x86_64": (28, 28, 43, 28, 28),
    "arm64": (24, 24, 24, 24, 24),
    "riscv64": (12, 12, 12, 12, 12),
}
WANTS_PARTIAL_CALLS = (
    ("libp2p_on_publish", 0), ("libp2p_on_validation", 0), ("libp2p_on_partial_peers", 0),
    ("libp2p_emit_gossip", 0), ("libp2p_emit_gossip", 1),
)

FANOUT_CLEAR_ALLOCATIONS = {
    "x86_64": (4, "4883ec18"), "arm64": (0, "a9bb7bfd"), "riscv64": (0, "7139"),
}
FANOUT_MAINTAIN_OFFSETS = {"x86_64": 244, "arm64": 236, "riscv64": 160}
GOSSIP_IN_READY = {
    "x86_64": (40, 24, "4883ec28", ((55, 5),)),
    "arm64": (64, 40, "a9bc7bfd", ((48, 5),)),
    "riscv64": (48, 32, "7179", ((34, 5),)),
}


def check_callers(runner, target, isa, leaf, nm, listing):
    expected = {}
    positions = {address: index for index, (address, _, _) in enumerate(listing)}
    sends = linked_address(runner, target, 1, nm, "libp2p_sends_partial")
    relocated = listing[positions[sends]][1] == SEND_PARTIAL_ALLOCATIONS[isa]
    wants = linked_address(runner, target, 1, nm, "libp2p_wants_partial")
    wants_moved = listing[positions[wants]][1] == WANTS_PARTIAL_ALLOCATIONS[isa]
    moves = dict(zip(WANTS_PARTIAL_CALLS, WANTS_PARTIAL_RELOCATION[isa], strict=True))
    fanout = linked_address(runner, target, 1, nm, "libp2p_fanout_clear_topic")
    alloc_index, opcode = FANOUT_CLEAR_ALLOCATIONS[isa]
    fanout_moved = listing[positions[fanout] + alloc_index][1] == opcode
    for owner, (extent, slot, allocation, edges) in CALLERS[isa].items():
        base = linked_address(runner, target, 1, nm, owner)
        portable_ready = (owner == "libp2p_gossip_in_ready"
                          and listing[positions[base]][1] == GOSSIP_IN_READY[isa][2])
        if portable_ready:
            extent, slot, allocation, edges = GOSSIP_IN_READY[isa]
        alloc_index = positions[base] + (6 if isa == "x86_64" and not portable_ready else 0)
        if [r[1] for r in listing[alloc_index:alloc_index + len(allocation.split())]] != allocation.split() or slot % 8 or slot + (16 if portable_ready else 32) > extent:
            raise ValueError(f"{runner}: {owner} has a different stack allocation")
        for index, (offset, frame) in enumerate(edges):
            if fanout_moved and owner == "libp2p_fanout_maintain":
                offset = FANOUT_MAINTAIN_OFFSETS[isa]
            if relocated:
                offset += SEND_PARTIAL_RELOCATION[isa].get(owner, 0)
            if wants_moved:
                offset += moves.get((owner, index), 0)
            expected[base + offset] = (owner, offset, frame, extent, slot)
    calls = []
    for index, (address, _, operation) in enumerate(listing):
        branch = re.match(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?: |$)", operation)
        if not branch or int(branch[1], 16) != leaf:
            continue
        if address not in expected:
            raise ValueError(f"{runner}: unexpected PeerAt call at {address:#x}")
        owner, offset, frame, extent, slot = expected.pop(address)
        prefix, suffix = (part.split() for part in FRAMES[isa][frame])
        before = [row[1] for row in listing[index - len(prefix):index]]
        after = [row[1] for row in listing[index + 1:index + 1 + len(suffix)]]
        if before != prefix or after != suffix:
            raise ValueError(f"{runner}: {owner}+{offset} has different argument or result bytes")
        calls.append({"caller": owner, "offset": offset, "frame": extent, "index_slot": slot,
                      "output_slot": slot + 8, "setup": before, "result": after})
    if expected:
        raise ValueError(f"{runner}: missing PeerAt call edges {sorted(expected)}")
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
        raise ValueError(f"x86 PeerAt decode differs: {decoded}")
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
        raise ValueError("expected three checked PeerAt instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: PeerAt image differs at {leaf:#x}")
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
