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
        ("48897c2430 4889742440 4889542448 4c89ff 488d742430 488d542438", "488b442438 488b7c2430 488b742440 488b542448 4c01f8"),
        ("48897c2450 4889742460 4889542468 4c89ff 488d742450 488d542458", "488b442458 488b7c2450 488b742460 488b542468 4c01f8"),
    ),
    "arm64": (
        ("f90033e0 f9003be3 aa1b03e0 910183e1 9101a3e2", "f94037e0 f9403be3 8b000360"),
        ("f9003be0 f90043e3 aa1b03e0 9101c3e1 9101e3e2", "f9403fe0 f94043e3 8b000360"),
        ("f9004be0 f90053e3 aa1b03e0 910243e1 910263e2", "f9404fe0 f94053e3 8b000360"),
    ),
    "riscv64": (
        ("f8aa e136 8566 188c 18b0", "7566 668a 9566"),
        ("e12a e936 8566 010c 0130", "652a 66ca 9566"),
        ("f12a f936 8566 110c 1130", "752a 76ca 9566"),
    ),
}

# Offsets from each callable symbol and indexes into the reviewed frame sequences.
CALLERS = {
    "x86_64": {
        "libp2p_gs_idontwant": ((176, 0),),
        "libp2p_gossip_out_ready": ((49, 0),),
        "libp2p_gossip_in_ready": ((57, 0),),
        "libp2p_rpc_handle": ((60, 0),),
        "libp2p_peer_topic": ((84, 0),),
        "libp2p_rpc_msg": ((449, 1),),
        "libp2p_ctl_extensions": ((52, 0),),
        "libp2p_rpc_partial": ((123, 2), (490, 2)),
        "libp2p_prune_to": ((92, 0),),
        "libp2p_ctl_graft": ((164, 0), (286, 0)),
        "libp2p_ctl_ihave": ((52, 1),),
        "libp2p_ctl_iwant": ((52, 0),),
        "libp2p_ctl_idontwant": ((73, 0),),
        "libp2p_mesh_add": ((87, 0),),
        "libp2p_candidates": ((100, 1),),
        "libp2p_on_publish": ((404, 0),),
        "libp2p_on_validation": ((391, 0),),
        "libp2p_on_partial_peers": ((409, 0),),
        "libp2p_heartbeat": ((160, 0),),
        "libp2p_mesh_maintain": ((113, 0),),
        "libp2p_fanout_maintain": ((137, 0),),
        "libp2p_emit_gossip": ((547, 0), (762, 0)),
        "libp2p_score_decay": ((60, 0),),
    },
    "arm64": {
        "libp2p_gs_idontwant": ((200, 0),),
        "libp2p_gossip_out_ready": ((56, 0),),
        "libp2p_gossip_in_ready": ((64, 0),),
        "libp2p_rpc_handle": ((68, 0),),
        "libp2p_peer_topic": ((92, 0),),
        "libp2p_rpc_msg": ((380, 1),),
        "libp2p_ctl_extensions": ((64, 0),),
        "libp2p_rpc_partial": ((92, 2), (380, 2)),
        "libp2p_prune_to": ((104, 0),),
        "libp2p_ctl_graft": ((164, 0), (260, 0)),
        "libp2p_ctl_ihave": ((64, 1),),
        "libp2p_ctl_iwant": ((64, 0),),
        "libp2p_ctl_idontwant": ((72, 0),),
        "libp2p_mesh_add": ((108, 0),),
        "libp2p_candidates": ((108, 1),),
        "libp2p_on_publish": ((356, 0),),
        "libp2p_on_validation": ((340, 0),),
        "libp2p_on_partial_peers": ((340, 0),),
        "libp2p_heartbeat": ((148, 0),),
        "libp2p_mesh_maintain": ((124, 0),),
        "libp2p_fanout_maintain": ((164, 0),),
        "libp2p_emit_gossip": ((460, 0), (604, 0)),
        "libp2p_score_decay": ((68, 0),),
    },
    "riscv64": {
        "libp2p_gs_idontwant": ((154, 0),),
        "libp2p_gossip_out_ready": ((44, 0),),
        "libp2p_gossip_in_ready": ((48, 0),),
        "libp2p_rpc_handle": ((50, 0),),
        "libp2p_peer_topic": ((66, 0),),
        "libp2p_rpc_msg": ((280, 1),),
        "libp2p_ctl_extensions": ((48, 0),),
        "libp2p_rpc_partial": ((70, 2), (276, 2)),
        "libp2p_prune_to": ((78, 0),),
        "libp2p_ctl_graft": ((114, 0), (176, 0)),
        "libp2p_ctl_ihave": ((48, 1),),
        "libp2p_ctl_iwant": ((48, 0),),
        "libp2p_ctl_idontwant": ((56, 0),),
        "libp2p_mesh_add": ((86, 0),),
        "libp2p_candidates": ((72, 1),),
        "libp2p_on_publish": ((282, 0),),
        "libp2p_on_validation": ((300, 0),),
        "libp2p_on_partial_peers": ((292, 0),),
        "libp2p_heartbeat": ((118, 0),),
        "libp2p_mesh_maintain": ((88, 0),),
        "libp2p_fanout_maintain": ((118, 0),),
        "libp2p_emit_gossip": ((394, 0), (506, 0)),
        "libp2p_score_decay": ((50, 0),),
    },
}

def check_callers(runner, target, isa, leaf, nm, listing):
    expected = {}
    for owner, edges in CALLERS[isa].items():
        base = linked_address(runner, target, 1, nm, owner)
        for offset, frame in edges:
            expected[base + offset] = (owner, offset, frame)
    calls = []
    for index, (address, _, operation) in enumerate(listing):
        branch = re.match(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?: |$)", operation)
        if not branch or int(branch[1], 16) != leaf:
            continue
        if address not in expected:
            raise ValueError(f"{runner}: unexpected PeerAt call at {address:#x}")
        owner, offset, frame = expected.pop(address)
        prefix, suffix = (part.split() for part in FRAMES[isa][frame])
        before = [row[1] for row in listing[index - len(prefix):index]]
        after = [row[1] for row in listing[index + 1:index + 1 + len(suffix)]]
        if before != prefix or after != suffix:
            raise ValueError(f"{runner}: {owner}+{offset} has different argument or result bytes")
        calls.append({"caller": owner, "offset": offset, "setup": before, "result": after})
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
