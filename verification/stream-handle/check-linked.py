#!/usr/bin/env python3
"""Check the exact linked StreamHandle wrapper, callee, and seven incoming calls."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[2]
HANDLE = runpy.run_path(str(ROOT / "tests/verify/handle_linked_image.py"))
RELOCATION = runpy.run_path(str(ROOT / "verification/mplex-header/check-linked.py"))
SYMBOL = "libp2p_stream_handle"
CALLERS = ("stream_kill", "stream_data", "stream_abort", "stream_ms", "stream_ms",
           "stream_remote_fin", "quic_emit")

# Exact owner-relative instruction sites and ABI setup/result bytes.
SITES = {
    "x86_64": {
        "setup": "4c29f8 4889442428 4c89ff 488d742428 488d542430",
        "ms": "4c29f8 4889442448 4c89ff 488d742448 488d542450",
        "slots": (40, 72), "frames": ("4883ec38", "4881ecc8000000", "4883ec58"),
        "sources": ("4889d8",) * 6 + ("4889e8",),
        "loads": ("488b442430", "488b442450"),
        "destinations": ("4989442410", "49894510", "4989442410", "49894510",
                         "49894510", "48894510", "4989442418"),
        "offsets": (0xa2, 0xee, 0x8b, 0x18c, 0x439, 0xaa, 0xe4),
    },
    "arm64": {
        "setup": "f90033e3 aa1b03e0 910183e1 9101a3e2",
        "ms": "f90043e3 aa1b03e0 910203e1 910223e2",
        "slots": (96, 128), "frames": ("a9b97bfd", "a9b07bfd", "a9b77bfd"),
        "sources": ("cb1b0263",) * 6 + ("cb1b0283",),
        "loads": ("f94037e3", "f94047e3"),
        "destinations": ("f9000aa3", "f9000ac3", "f9000aa3", "f9000aa3",
                         "f9000ac3", "f9000a83", "f9000ea3"),
        "offsets": (0xa0, 0xe8, 0x94, 0x144, 0x364, 0xac, 0xc0),
    },
    "riscv64": {
        "setup": "f896 8566 188c 18b0",
        "ms": "e916 8566 090c 0930",
        "slots": (112, 144), "frames": ("7119", "716d", "7135"),
        "sources": ("419482b3",) * 6 + ("419902b3",),
        "loads": ("72e6", "62ea"),
        "destinations": ("0059b823", "005a3823", "0059b823", "0059b823",
                         "005a3823", "00593823", "0059bc23"),
        "offsets": (0x7c, 0xb0, 0x70, 0x110, 0x2d2, 0x8a, 0x96),
    },
}

EMIT_FRAME = {"x86_64": "4883ec48", "arm64": "a9b87bfd", "riscv64": "7175"}

X86 = (
    (0, "sub rsp, 0x38"), (4, "mov rax, qword ptr [rsi]"),
    (7, "mov qword ptr [rsp + 0x20], rax"), (12, "mov rax, qword ptr [rdi + 0x520]"),
    (19, "mov qword ptr [rsp + 0x28], rax"), (24, "movabs rax, 0x1d37a6f4e"),
    (34, "mov qword ptr [rsp + 0x30], rax"), (39, "lea rsi, [rsp + 0x20]"),
    (44, "call"), (49, "add rsp, 0x38"), (53, "ret"),
)


def check_callers(runner, target, isa, entry, listing, nm):
    spec = SITES[isa]
    locations = {row[0]: i for i, row in enumerate(listing)}
    calls = []
    for i, function in enumerate(CALLERS):
        owner = "libp2p_" + function
        start = HANDLE["linked_address"](runner, target, 1, nm, owner)
        index = locations[start]
        match = int(function == "stream_ms")
        frame_class = 2 if match else int(function == "stream_data")
        frame = (EMIT_FRAME[isa] if function in ("quic_emit", "stream_abort", "stream_kill")
                 else spec["frames"][frame_class])
        saved = HANDLE["SAVED"][isa].split()
        prologue = saved + [frame] if isa == "x86_64" else [frame] + saved
        if [row[1] for row in listing[index:index + len(prologue)]] != prologue:
            raise ValueError(f"{target}: {owner} caller frame differs")
        prefix = [spec["sources"][i], *spec["ms" if match else "setup"].split()]
        call_address = start + spec["offsets"][i]
        at_call = locations.get(call_address)
        if at_call is None:
            raise ValueError(f"{target}: {owner} call does not start at its reviewed instruction")
        suffix = [spec["loads"][match], spec["destinations"][i]]
        if ([row[1] for row in listing[at_call - len(prefix):at_call]] != prefix or
            [row[1] for row in listing[at_call + 1:at_call + 3]] != suffix):
            raise ValueError(f"{target}: {owner} pointer setup or result copy differs")
        calls.append({"caller": owner, "address": call_address, "input_slot": spec["slots"][match]})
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
    callee = linked(args.runner, args.target, len(callee_bytes), args.nm, HANDLE["LEAF"])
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
        raise ValueError(f"{args.target}: linked wrapper or Handle image differs")
    if RELOCATION["call_target"](isa, site, actual[offset:end]) != callee:
        raise ValueError(f"{args.target}: wrapper call does not resolve to linked Handle")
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
