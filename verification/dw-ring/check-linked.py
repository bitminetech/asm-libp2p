#!/usr/bin/env python3
"""Check the exact linked DwRing leaf and both direct callers."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[2]
HANDLE = runpy.run_path(str(ROOT / "tests/verify/handle_linked_image.py"))
RELOCATION = runpy.run_path(str(ROOT / "verification/mplex-header/check-linked.py"))
SYMBOL = "libp2p_dw_ring"

# Caller, call offset, local input slot, frame allocation, and result consumer.
SITES = {
    "x86_64": (
        ("libp2p_gossip_peer_up", 0x4b, 64, 136, "4881ec88000000", "488b742420"),
        ("libp2p_rpc_control", 0x18c, 32, 104, "4883ec68", "4889c2"),
    ),
    "arm64": (
        ("libp2p_gossip_peer_up", 0x3c, 48, 112, "a9b97bfd", "f9400be1"),
        ("libp2p_rpc_control", 0x15c, 96, 160, "a9b67bfd", "aa0003e2"),
    ),
    "riscv64": (
        ("libp2p_gossip_peer_up", 0x3c, 48, 112, "f9010113", "01013583"),
        ("libp2p_rpc_control", 0x104, 112, 176, "7171", "862a"),
    ),
}
# The input is forwarded unchanged. Only the offset output is local.
PEER_UP = {
    "x86_64": ("4881ec88000000 48897c2420 4889742428 4c8b0e 49c7c2b8000000 4d0fafca 4c8b8730050000 4d01c8 4c89442430 4901f8 48c7c100000000 498988a8000000 498988b0000000 488d542440",
              "488b742420 4c8b8e98040000 49c7c230000000 4d0fafca 4c894c2448 48c7c100000000 48894c2450 4c894c2458 4c8b442440 4c01c6 488d7c2448"),
    "arm64": ("a9b97bfd 910003fd f9000be0 f9000fe1 f9400025 d2801706 9b067ca5 f9429804 8b050084 f90013e4 8b000084 d2800003 f9005483 f9005883 9100c3e2",
              "f9400be1 f9424c25 d2800606 9b067ca5 f9001fe5 d2800003 f90023e3 f90027e5 f9401be4 8b040021 9100e3e0"),
    "riscv64": ("f9010113 00113423 00a13823 00b13c23 0005b783 0b800813 030787b3 53053703 00f70733 02e13023 00a70733 00000693 0ad73423 0ad73823 03010613",
              "01013583 4985b783 03000813 030787b3 02f13c23 00000693 04d13023 04f13423 03013703 00e585b3 03810513"),
}
POINTER_SETUP = {
    "x86_64": "48897c2420 4c89ff 488d742420 488d542428",
    "arm64": "f90033e0 aa1b03e0 910183e1 9101a3e2",
    "riscv64": "f8aa 8566 188c 18b0",
}
POINTER_RESULT = {
    "x86_64": "488b442428 4c01f8",
    "arm64": "f94037e0 8b000360",
    "riscv64": "7566 9566",
}
X86 = (
    (0, "mov rax, qword ptr [rdi + 0x498]"),
    (7, "imul rax, qword ptr [rsi]"),
    (11, "lea rax, [rax + 2*rax]"),
    (15, "shl rax, 0x4"),
    (19, "add rax, qword ptr [rdi + 0x5c8]"),
    (26, "mov qword ptr [rdx], rax"),
    (29, "xor eax, eax"),
    (31, "ret"),
)

def check_callers(runner, target, isa, entry, listing, nm):
    locations = {row[0]: i for i, row in enumerate(listing)}
    calls = []
    for owner, offset, slot, extent, frame, use in SITES[isa]:
        prefix = POINTER_SETUP[isa].split()
        suffix = POINTER_RESULT[isa].split() + [use]
        if slot % 8 or slot + 16 > extent:
            raise ValueError(f"{target}: {owner} has no aligned disjoint argument words")
        start = HANDLE["linked_address"](runner, target, 1, nm, owner)
        index = locations[start]
        saved = HANDLE["SAVED"][isa].split()
        prologue = saved + [frame] if isa == "x86_64" else [frame] + saved
        if owner == "libp2p_gossip_peer_up":
            prefix, suffix = (part.split() for part in PEER_UP[isa])
            prologue = [frame]
        if [row[1] for row in listing[index:index + len(prologue)]] != prologue:
            raise ValueError(f"{target}: {owner} caller frame differs")
        call_address = start + offset
        at_call = locations.get(call_address)
        if at_call is None:
            raise ValueError(f"{target}: {owner} call does not start at its reviewed instruction")
        if ([row[1] for row in listing[at_call - len(prefix):at_call]] != prefix or
            [row[1] for row in listing[at_call + 1:at_call + 1 + len(suffix)]] != suffix):
            raise ValueError(f"{target}: {owner} pointer setup or result conversion differs")
        calls.append({"caller": owner, "address": call_address, ("output_slot" if owner == "libp2p_gossip_peer_up" else "input_slot"): slot})
    # Read each candidate branch as an instruction. A decoder mismatch cannot
    # change which direct incoming edges the receipt admits.
    incoming = set()
    for address, raw, op in listing:
        word = bytes.fromhex(raw)
        if isa != "x86_64":
            word = word[::-1]
        if op.split(" ", 1)[0] not in ("bl", "jal", "call", "callq"):
            continue
        try:
            destination = RELOCATION["call_target"](isa, address, word)
        except ValueError:
            continue
        if destination == entry:
            incoming.add(address)
    if incoming != {call["address"] for call in calls}:
        raise ValueError(f"{target}: direct callers do not match the two reviewed call sites")
    return calls



def verify(args):
    isa = args.target.split("-", 1)[1]
    model = bytes(json.loads(args.model.read_text())[isa])
    address = HANDLE["linked_address"](args.runner, args.target, len(model), args.nm, SYMBOL)
    if address % {"arm64": 4, "riscv64": 2, "x86_64": 1}[isa]:
        raise ValueError(f"{args.target}: unaligned function entry")
    actual = HANDLE["text_bytes"](args.runner, address, len(model), args.objdump)
    if actual != model:
        raise ValueError(f"{args.target}: linked DwRing image differs")
    listing = HANDLE["disassembly"](args.runner, args.objdump, isa)
    callers = check_callers(args.runner, args.target, isa, address, listing, args.nm)
    if isa == "x86_64":
        decoded = tuple((pc - address, op.split(" #", 1)[0])
                        for pc, _, op in listing if address <= pc < address + len(model))
        if decoded != X86:
            raise ValueError(f"{args.target}: scoped x86 decode differs from LLVM: {decoded}")
    return {"target": args.target, "entry": SYMBOL, "address": address, "callers": callers,
            "image_sha256": hashlib.sha256(actual).hexdigest(),
            "runner_sha256": hashlib.sha256(args.runner.read_bytes()).hexdigest()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=HANDLE["TARGETS"])
    parser.add_argument("--runner", type=Path, required=True)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    print(json.dumps(verify(parser.parse_args()), sort_keys=True))


if __name__ == "__main__":
    main()
