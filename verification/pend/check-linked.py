#!/usr/bin/env python3
"""Check the exact linked Pend wrapper, Slot callee, and both incoming calls."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[2]
HANDLE = runpy.run_path(str(ROOT / "tests/verify/handle_linked_image.py"))
RELOCATION = runpy.run_path(str(ROOT / "verification/mplex-header/check-linked.py"))
SYMBOL = "libp2p_pend"
# Symbol, call offset, local handle word, prologue allocation, setup and result.
SITES = {
    "x86_64": (
        ("libp2p_on_message_id", 0x2a, 32, "4881ecc8000000",
         "4889fb 488b7b10 48897c2420 4c89ff 488d742420 488d542428", "488b442428 4d8d0407 4885c0 490f45c0 4885c0"),
        ("libp2p_on_validation", 0x2a, 32, "4881ec88000000",
         "4889fb 488b7b10 48897c2420 4c89ff 488d742420 488d542428", "488b442428 4d8d0407 4885c0 490f45c0 4885c0"),
    ),
    "arm64": (
        ("libp2p_on_message_id", 0x34, 96, "a9b07bfd",
         "aa0003f3 f9400a60 f90033e0 aa1b03e0 910183e1 9101a3e2", "f94037e0 8b000364 f100001f 9a9f1080"),
        ("libp2p_on_validation", 0x34, 96, "a9b47bfd",
         "aa0003f3 f9400a60 f90033e0 aa1b03e0 910183e1 9101a3e2", "f94037e0 8b000364 f100001f 9a9f1080"),
    ),
    "riscv64": (
        ("libp2p_on_message_id", 0x28, 112, "716d",
         "84aa 6888 f8aa 8566 188c 18b0", "7566 c111 9566"),
        ("libp2p_on_validation", 0x28, 112, "7155",
         "84aa 6888 f8aa 8566 188c 18b0", "7566 c111 9566"),
    ),
}

X86 = (
    (0, "sub rsp, 0x38"), (4, "mov rcx, rdx"), (7, "mov rdx, rsi"),
    (10, "mov rax, qword ptr [rdi + 0x590]"), (17, "mov qword ptr [rsp + 0x20], rax"),
    (22, "mov rax, qword ptr [rdi + 0x598]"), (29, "mov qword ptr [rsp + 0x28], rax"),
    (34, "mov qword ptr [rsp + 0x30], 0x60"), (43, "lea rsi, [rsp + 0x20]"),
    (48, "call"), (53, "add rsp, 0x38"), (57, "ret"),
)

def check_callers(runner, target, isa, entry, listing, nm):
    locations = {row[0]: i for i, row in enumerate(listing)}
    calls = []
    for owner, offset, slot, frame, before, after in SITES[isa]:
        prefix, suffix = before.split(), after.split()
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
        raise ValueError(f"{target}: direct callers do not match the two reviewed call sites")
    return calls


def verify(args):
    isa = args.target.split("-", 1)[1]
    model = json.loads(args.model.read_text())[isa]
    wrapper = bytearray(model["wrapper"])
    callee_bytes = bytes(model["callee"])
    linked = HANDLE["linked_address"]
    address = linked(args.runner, args.target, len(wrapper), args.nm, SYMBOL)
    callee = linked(args.runner, args.target, len(callee_bytes), args.nm, "libp2p_slot")
    alignment = {"arm64": 4, "riscv64": 2, "x86_64": 1}[isa]
    if address % alignment or callee % alignment:
        raise ValueError(f"{args.target}: unaligned function entry")
    offset = model["call_offset"]
    site = address + offset
    encode = RELOCATION["encode_call"]
    placed = encode(isa, site, callee)
    end = offset + len(placed)
    if wrapper[offset:end] != encode(isa, site, address + model["template_delta"]):
        raise ValueError(f"{args.target}: model template call differs from its declared placement")
    wrapper[offset:end] = placed
    if not (callee + len(callee_bytes) <= address or address + len(wrapper) <= callee):
        raise ValueError(f"{args.target}: wrapper and callee images overlap")
    text_bytes = HANDLE["text_bytes"]
    actual = text_bytes(args.runner, address, len(wrapper), args.objdump)
    if actual != wrapper or text_bytes(args.runner, callee, len(callee_bytes), args.objdump) != callee_bytes:
        raise ValueError(f"{args.target}: linked wrapper or Slot image differs")
    if RELOCATION["call_target"](isa, site, actual[offset:end]) != callee:
        raise ValueError(f"{args.target}: wrapper call does not resolve to linked Slot")
    listing = HANDLE["disassembly"](args.runner, args.objdump, isa)
    callers = check_callers(args.runner, args.target, isa, address, listing, args.nm)
    if isa == "x86_64":
        decoded = tuple((pc - address, op.split(" ", 1)[0] if pc == site else op.split(" #", 1)[0])
                        for pc, _, op in listing if address <= pc < address + len(wrapper))
        if decoded != X86:
            raise ValueError(f"{args.target}: scoped x86 decode differs from LLVM: {decoded}")
    return {"target": args.target, "entry": SYMBOL, "address": address, "callee": callee,
            "callee_delta": callee - address, "callers": callers,
            "image_sha256": hashlib.sha256(actual).hexdigest(),
            "callee_image_sha256": hashlib.sha256(callee_bytes).hexdigest(),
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
