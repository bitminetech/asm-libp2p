#!/usr/bin/env python3
"""Check the exact linked Peer wrapper, Slot callee, and all five incoming calls."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[2]
HANDLE = runpy.run_path(str(ROOT / "tests/verify/handle_linked_image.py"))
RELOCATION = runpy.run_path(str(ROOT / "verification/mplex-header/check-linked.py"))
SYMBOL = "libp2p_peer"
# Symbol, call offset, offset slot or legacy handle slot, prologue allocation, setup and result.
SITES = {
    "x86_64": (
        ('libp2p_on_disconnect', 29, 48, '4883ec68', '4883ec68 48897c2410 4889542418 48894c2420 4889742438 488d542430', '4c8b442430 4983f800 0f8494000000'),
        ("libp2p_on_open_stream", 0x2b, 88, "4881ec98000000",
         "48897c2420 4889742428 4889542430 48c7c106000000 48894c2438 4883c610 488d542458", "4c8b442458 4d85c0 0f8420010000"),
        ("libp2p_on_app_score", 0x13, 48, "4883ec38",
         "48897c2420 4889742428 488d542430", "488b442430 4885c0 7412"),
    ),
    "arm64": (
        ('libp2p_on_disconnect', 28, 48, 'a9ba7bfd 910003fd', 'a9ba7bfd 910003fd f9000be0 f9000fe2 f90013e3 f9001fe1 9100c3e2', 'f9401be4 f100009f 54000420'),
        ("libp2p_on_open_stream", 0x24, 72, "a9b87bfd 910003fd",
         "f9000be0 f9000fe1 f90013e2 d28000c3 f90017e3 91004021 910123e2", "f94027e4 b4000724"),
        ("libp2p_on_app_score", 0x10, 32, "a9bd7bfd",
         "a90107e0 910083e2", "f94013e3 b40000a3"),
    ),
    "riscv64": (
        ('libp2p_on_disconnect', 28, 48, 'fa010113 00113423', 'fa010113 00113423 00a13823 00c13c23 02d13023 02b13c23 03010613', '03013703 06070e63'),
        ("libp2p_on_open_stream", 0x24, 72, "f8010113 00113423",
         "00a13823 00b13c23 02c13023 00600693 02d13423 01058593 04810613", "04813703 0e070263"),
        ("libp2p_on_app_score", 0xa, 16, "1101",
         "e02a e42e 0810", "62c2 00028963"),
    ),
}

X86 = (
    (0, "sub rsp, 0x58"), (4, "mov qword ptr [rsp + 0x38], rdi"),
    (9, "mov qword ptr [rsp + 0x40], rdx"), (14, "mov rdx, rsi"),
    (17, "mov rax, qword ptr [rdi + 0x530]"), (24, "mov qword ptr [rsp + 0x20], rax"),
    (29, "mov rax, qword ptr [rdi + 0x538]"), (36, "mov qword ptr [rsp + 0x28], rax"),
    (41, "mov qword ptr [rsp + 0x30], 0xb8"), (50, "lea rsi, [rsp + 0x20]"),
    (55, "lea rcx, [rsp + 0x48]"), (60, "call"),
    (65, "mov rax, qword ptr [rsp + 0x48]"), (70, "test rax, rax"), (73, "je"),
    (75, "mov rcx, qword ptr [rsp + 0x38]"), (80, "add rcx, rax"), (83, "xor edx, edx"),
    (85, "cmp dword ptr [rcx + 0x4], 0x1"), (89, "cmovne rax, rdx"),
    (93, "mov rdx, qword ptr [rsp + 0x40]"), (98, "mov qword ptr [rdx], rax"),
    (101, "xor eax, eax"), (103, "add rsp, 0x58"), (107, "ret"),
)

def check_callers(runner, target, isa, entry, listing, nm):
    locations = {row[0]: i for i, row in enumerate(listing)}
    calls = []
    for owner, offset, slot, frame, before, after in SITES[isa]:
        prefix, suffix = before.split(), after.split()
        start = HANDLE["linked_address"](runner, target, 1, nm, owner)
        index = locations[start]
        saved = HANDLE["SAVED"][isa].split()
        if owner in ("libp2p_on_open_stream", "libp2p_on_disconnect"):
            prologue = frame.split()
        elif owner == "libp2p_on_app_score":
            prologue = [frame] + {"x86_64": [], "arm64": ["910003fd"], "riscv64": ["ec06"]}[isa]
        else:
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
        slot_name = "output_slot" if owner in ("libp2p_on_app_score", "libp2p_on_open_stream", "libp2p_on_disconnect") else "input_slot"
        calls.append({"caller": owner, "address": call_address, slot_name: slot})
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
        raise ValueError(f"{target}: direct callers do not match the five reviewed call sites")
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
        decoded = tuple((pc - address, op.split(" ", 1)[0] if pc in (site, address + 73) else op.split(" #", 1)[0])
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
