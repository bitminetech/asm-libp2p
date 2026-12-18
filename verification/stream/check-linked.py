#!/usr/bin/env python3
"""Check the exact linked Stream wrapper, Slot callee, and both incoming calls."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[2]
HANDLE = runpy.run_path(str(ROOT / "tests/verify/handle_linked_image.py"))
RELOCATION = runpy.run_path(str(ROOT / "verification/mplex-header/check-linked.py"))
SYMBOL = "libp2p_stream"
# Symbol, call offset, local handle word, prologue allocation, setup and result.
SITES = {
    "x86_64": (
        ("libp2p_app_stream", 0x20, 40, "4883ec38",
         "48897c2428 4c89ff 488d742428 488d542430", "488b442430 4d8d0407 4885c0 490f45c0"),
        ('libp2p_q_opened', 68, 72, '4881ec98000000', '4889f9 4889f7 4889ce 48897c2420 4889742428 4889542430 4c8b4610 4c89442438 488b4e20 4885c9 0f84ae000000 48894c2448 488d742448 488d542440', '4c8b442440 4d85c0 0f84ef000000 488b7c2420 4901f8 498b4810 4885c9'),
    ),
    "arm64": (
        ("libp2p_app_stream", 0x2c, 96, "a9b97bfd",
         "f90033e0 aa1b03e0 910183e1 9101a3e2", "f94037e0 8b000364 f100001f 9a9f1080"),
        ('libp2p_q_opened', 60, 56, 'a9b87bfd', '910003fd aa0003e3 aa0103e0 aa0303e1 f9000be0 f9000fe1 f90013e2 f9400824 f90017e4 f9401023 b4000423 f9001fe3 9100e3e1 9100c3e2', 'f9401be4 b4000624 f9400be0 8b000084 f9400883 b50005a3'),
    ),
    "riscv64": (
        ("libp2p_app_stream", 0x24, 112, "7119",
         "f8aa 8566 188c 18b0", "7566 c111 9566"),
        ('libp2p_q_opened', 60, 56, 'f8010113', '00113423 00050693 00058513 00068593 00a13823 00b13c23 02c13023 0105b703 02e13423 0205b683 08068063 02d13c23 03810593 03010613', '03013703 0c070063 01013503 00a70733 01073683 0a069863'),
    ),
}

# AppStream receives explicit aligned state, handle and offset buffers.
# These rows pin its complete prologue and the exact call handoff.
APP_STREAM_ABI = {
    "x86_64": (0x13, "4883ec38", "48897c2420 4889542428 488d542430",
               "488b7c2420 488b542428 488b442430 4885c0 7415"),
    "arm64": (0x10, "a9bd7bfd 910003fd", "a9010be0 910083e2",
              "a94113e3 f94013e5 b4000105"),
    "riscv64": (0xa, "1101 ec06", "e02a e432 0810",
                "6282 6322 63c2 00038f63"),
}

X86 = (
    (0, "sub rsp, 0x38"), (4, "mov rcx, rdx"), (7, "mov rdx, rsi"),
    (10, "mov rax, qword ptr [rdi + 0x520]"), (17, "mov qword ptr [rsp + 0x20], rax"),
    (22, "mov rax, qword ptr [rdi + 0x528]"), (29, "mov qword ptr [rsp + 0x28], rax"),
    (34, "mov qword ptr [rsp + 0x30], 0x170"), (43, "lea rsi, [rsp + 0x20]"),
    (48, "call"), (53, "add rsp, 0x38"), (57, "ret"),
)

def check_callers(runner, target, isa, entry, listing, nm):
    locations = {row[0]: i for i, row in enumerate(listing)}
    calls = []
    for owner, offset, slot, frame, before, after in SITES[isa]:
        start = HANDLE["linked_address"](runner, target, 1, nm, owner)
        index = locations[start]
        new_offset, new_frame, new_before, new_after = APP_STREAM_ABI[isa]
        new_prologue = new_frame.split()
        if owner == "libp2p_app_stream" and [row[1] for row in
                listing[index:index + len(new_prologue + new_before.split())]] == new_prologue + new_before.split():
            offset, slot, before, after = new_offset, None, new_before, new_after
            prologue = new_prologue
        elif owner == "libp2p_q_opened":
            prologue = [frame]
        else:
            saved = HANDLE["SAVED"][isa].split()
            prologue = saved + [frame] if isa == "x86_64" else [frame] + saved
        prefix, suffix = before.split(), after.split()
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
