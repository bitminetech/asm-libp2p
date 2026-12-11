#!/usr/bin/env python3
"""Check the exact linked DwRing leaf and all three direct callers."""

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
        ("libp2p_dontwant", 0x36, 32, 88, "4883ec58", "4989c4"),
        ("libp2p_gossip_peer_up", 0x5b, 32, 88, "4883ec58", "4889c7"),
        ("libp2p_ctl_idontwant", 0xa9, 32, 232, "4881ece8000000", "4889442408"),
    ),
    "arm64": (
        ("libp2p_dontwant", 0x3c, 96, 144, "a9b77bfd", "aa0003f5"),
        ("libp2p_gossip_peer_up", 0x54, 96, 144, "a9b77bfd", "f9424f69"),
        ("libp2p_ctl_idontwant", 0x8c, 96, 288, "a9ae7bfd", "aa0003f8"),
    ),
    "riscv64": (
        ("libp2p_dontwant", 0x30, 112, 160, "7135", "89aa"),
        ("libp2p_gossip_peer_up", 0x40, 112, 160, "7135", "498cb283"),
        ("libp2p_ctl_idontwant", 0x64, 112, 304, "7169", "8b2a"),
    ),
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
        if [row[1] for row in listing[index:index + len(prologue)]] != prologue:
            raise ValueError(f"{target}: {owner} caller frame differs")
        call_address = start + offset
        at_call = locations.get(call_address)
        if at_call is None:
            raise ValueError(f"{target}: {owner} call does not start at its reviewed instruction")
        if ([row[1] for row in listing[at_call - len(prefix):at_call]] != prefix or
            [row[1] for row in listing[at_call + 1:at_call + 1 + len(suffix)]] != suffix):
            raise ValueError(f"{target}: {owner} pointer setup or result conversion differs")
        calls.append({"caller": owner, "address": call_address, "input_slot": slot})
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
        raise ValueError(f"{target}: direct callers do not match the three reviewed call sites")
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
