#!/usr/bin/env python3
"""Check the exact linked BackoffSecs leaf and its direct caller."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[2]
HANDLE = runpy.run_path(str(ROOT / "tests/verify/handle_linked_image.py"))
RELOCATION = runpy.run_path(str(ROOT / "verification/mplex-header/check-linked.py"))
SYMBOL = "libp2p_backoff_secs"

# Call offset, disjoint input and output slots, frame bytes, prologue and result use.
SITES = {
    "x86_64": (122, 16, 88, 104, "4883ec68 48893c24", "488b3c24 488d742418"),
    "arm64": (116, 24, 96, 112, "a9b97bfd 910003fd f9000be0", "f9400be0 910083e1"),
    "riscv64": (144, 24, 96, 112, "f9010113 00113023 00a13423", "00813503 02010593"),
}
POINTER_SETUP = {
    "x86_64": "4c895c2410 488d7c2410 488d742458",
    "arm64": "f9000fe8 910063e0 910183e1",
    "riscv64": "00513c23 01810513 06010593",
}
X86 = (
    (0, "mov r8, qword ptr [rdi]"),
    (3, "mov rax, r8"),
    (6, "shr rax, 0x3"),
    (10, "movabs rcx, 0x20c49ba5e353f7cf"),
    (20, "mul rcx"),
    (23, "shr rdx, 0x4"),
    (27, "imul rcx, rdx, 0x3e8"),
    (34, "xor eax, eax"),
    (36, "cmp rcx, r8"),
    (39, "setne al"),
    (42, "add rax, rdx"),
    (45, "mov qword ptr [rsi], rax"),
    (48, "xor eax, eax"),
    (50, "ret"),
)


def check_callers(runner, target, isa, entry, listing, nm):
    locations = {row[0]: i for i, row in enumerate(listing)}
    calls = []
    owner = "libp2p_prune_to"
    for offset, slot, output, extent, frame, use in (SITES[isa],):
        prefix = POINTER_SETUP[isa].split()
        suffix = use.split()
        if slot % 8 or output % 8 or slot + 8 > output or output + 8 > extent:
            raise ValueError(f"{target}: {owner} has no aligned disjoint argument words")
        start = HANDLE["linked_address"](runner, target, 1, nm, owner)
        index = locations[start]
        prologue = frame.split()
        if [row[1] for row in listing[index:index + len(prologue)]] != prologue:
            raise ValueError(f"{target}: {owner} caller frame differs")
        call_address = start + offset
        at_call = locations.get(call_address)
        if at_call is None:
            raise ValueError(f"{target}: {owner} call does not start at its reviewed instruction")
        if ([row[1] for row in listing[at_call - len(prefix):at_call]] != prefix or
            [row[1] for row in listing[at_call + 1:at_call + 1 + len(suffix)]] != suffix):
            raise ValueError(f"{target}: {owner} pointer setup or result conversion differs")
        calls.append({"caller": owner, "address": call_address, "input_slot": slot, "output_slot": output})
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
        raise ValueError(f"{target}: direct callers do not match the reviewed call site")
    return calls



def verify(args):
    isa = args.target.split("-", 1)[1]
    model = bytes(json.loads(args.model.read_text())[isa])
    address = HANDLE["linked_address"](args.runner, args.target, len(model), args.nm, SYMBOL)
    if address % {"arm64": 4, "riscv64": 2, "x86_64": 1}[isa]:
        raise ValueError(f"{args.target}: unaligned function entry")
    actual = HANDLE["text_bytes"](args.runner, address, len(model), args.objdump)
    if actual != model:
        raise ValueError(f"{args.target}: linked BackoffSecs image differs")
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
