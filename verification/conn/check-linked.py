#!/usr/bin/env python3
"""Check the exact linked Conn wrapper, Slot callee, and six incoming calls."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[2]
HANDLE = runpy.run_path(str(ROOT / "tests/verify/handle_linked_image.py"))
RELOCATION = runpy.run_path(str(ROOT / "verification/mplex-header/check-linked.py"))
SYMBOL = "libp2p_conn"
CALLERS = ("on_dial_failed", "on_closed", "on_sent", "on_received",
           "q_connected", "q_dial_failed")
LARGE_FRAMES = {"on_received", "q_connected"}

# Exact instructions that allocate, populate and consume the aligned caller buffers.
SITES = {
    "x86_64": ("48897c2428 4c89ff 488d742428 488d542430",
               "488b442430 4d8d0407 4885c0 490f45c0", 40,
               ("4883ec38", "4881ecc8000000", "4881ecf8000000"), (0x24, 0x24, 0x27, 0x32, 0x2f, 0x27)),
    "arm64": ("f90033e0 aa1b03e0 910183e1 9101a3e2",
              "f94037e0 8b000364 f100001f 9a9f1080", 96,
              ("a9b97bfd", "a9b07bfd", "a9ad7bfd"), (0x30, 0x30, 0x34, 0x3c, 0x38, 0x34)),
    "riscv64": ("f8aa 8566 188c 18b0", "7566 c111 9566", 112,
                ("7119", "716d", "7129"), (0x26, 0x26, 0x28, 0x30, 0x2a, 0x28)),
}


# OnSent borrows the word at event+16. OnClosed, OnDialFailed and QDialFailed receive the handle pointer directly.
# Verify each private result slot and the following hit/miss branch.
ON_SENT = {
    "x86_64": (23, 16, 48, "4883ec38 48897c2420 4889742428 488d7610 488d542430",
               "488b442430 4885c0 742a"),
    "arm64": (20, 16, 32, "a9bd7bfd 910003fd a90107e0 91004021 910083e2",
              "f94013e8 b4000168"),
    "riscv64": (12, 16, 16, "1101 ec06 e02a e42e 05c1 0810",
                "63c2 02038263"),
}

ON_CLOSED = {
    "arm64": (24, 0, 48, "a9bc7bfd 910003fd f9000be0 f9000fe2 f90013e3 9100c3e2",
              "f9401be4 f100009f 54000280"),
    "x86_64": (24, 0, 48, "4883ec48 48897c2410 4889542418 48894c2420 488d542430",
              "4c8b442430 4983f800 7455"),
    "riscv64": (24, 0, 48, "fc010113 00113423 00a13823 00c13c23 02d13023 03010613",
              "03013703 04070663"),
}

ON_DIAL_FAILED = {
    "arm64": (24, 0, 48, "a9bc7bfd 910003fd f9000be0 f9000fe2 f90013e3 9100c3e2",
              "f9401be4 f100009f 540002c0"),
    "x86_64": (24, 0, 48, "4883ec48 48897c2410 4889542418 48894c2420 488d542430",
              "4c8b442430 4983f800 745b"),
    "riscv64": (24, 0, 48, "fc010113 00113423 00a13823 00c13c23 02d13023 03010613",
              "03013703 04070a63"),
}

Q_DIAL_FAILED = {
    "arm64": (28, 0, 48, "a9bc7bfd 910003fd f9000be0 f9000fe2 f90013e3 f9001fe1 9100c3e2",
              "f9401be4 f100009f 540002e0"),
    "x86_64": (29, 0, 48, "4883ec48 48897c2410 4889542418 48894c2420 4889742438 488d542430",
              "4c8b442430 4983f800 7461"),
    "riscv64": (28, 0, 48, "fc010113 00113423 00a13823 00c13c23 02d13023 02b13c23 03010613",
              "03013703 04070c63"),
}

BORROWED = {
    "q_dial_failed": Q_DIAL_FAILED, "on_sent": ON_SENT, "on_closed": ON_CLOSED, "on_dial_failed": ON_DIAL_FAILED,
}

X86 = (
    (0, "sub rsp, 0x38"), (4, "mov rcx, rdx"), (7, "mov rdx, rsi"),
    (10, "mov rax, qword ptr [rdi + 0x510]"), (17, "mov qword ptr [rsp + 0x20], rax"),
    (22, "mov rax, qword ptr [rdi + 0x518]"), (29, "mov qword ptr [rsp + 0x28], rax"),
    (34, "mov qword ptr [rsp + 0x30], 0x690"), (43, "lea rsi, [rsp + 0x20]"),
    (48, "call"), (53, "add rsp, 0x38"), (57, "ret"),
)

def check_callers(runner, target, isa, entry, listing, nm):
    before, after, slot, frames, offsets = SITES[isa]
    prefix, suffix = before.split(), after.split()
    locations = {row[0]: i for i, row in enumerate(listing)}
    calls = []
    if len(CALLERS) != len(offsets):
        raise ValueError(f"{target}: missing reviewed caller offsets")
    for function, offset in zip(CALLERS, offsets):
        owner = "libp2p_" + function
        start = HANDLE["linked_address"](runner, target, 1, nm, owner)
        index = locations[start]
        if function in BORROWED:
            call_offset, input_offset, output_slot, setup, result = BORROWED[function][isa]
            setup_words, result_words = setup.split(), result.split()
            call_address = start + call_offset
            at_call = locations.get(call_address)
            if (at_call != index + len(setup_words)
                    or [row[1] for row in listing[index:at_call]] != setup_words
                    or [row[1] for row in listing[at_call + 1:at_call + 1 + len(result_words)]] != result_words):
                raise ValueError(f"{target}: {owner} buffer setup or result check differs")
            calls.append({"caller": owner, "address": call_address,
                          "input_offset": input_offset, "output_slot": output_slot})
            continue
        frame = frames[2 if function == "q_connected" else int(function in LARGE_FRAMES)]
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
        raise ValueError(f"{target}: direct callers do not match the seven reviewed call sites")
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
