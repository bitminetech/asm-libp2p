#!/usr/bin/env python3
"""Check the exact linked StreamHandle wrapper, callee, and all incoming calls."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[2]
HANDLE = runpy.run_path(str(ROOT / "tests/verify/handle_linked_image.py"))
RELOCATION = runpy.run_path(str(ROOT / "verification/mplex-header/check-linked.py"))
SYMBOL = "libp2p_stream_handle"
CALLERS = ("stream_kill", "stream_data", "stream_ms", "stream_ms",
           "quic_emit")

# Exact owner-relative instruction sites and ABI setup/result bytes.
SITES = {
    "x86_64": {
        "setup": "4c29f8 4889442428 4c89ff 488d742428 488d542430",
        "ms": "4c29f8 4889442448 4c89ff 488d742448 488d542450",
        "slots": (40, 72), "frames": ("4883ec38", "4881ecc8000000", "4881ece8000000"),
        "sources": ("4889d8",) * 4 + ("4889e8",),
        "loads": ("488b442430", "488b442450"),
        "destinations": ('4989442410', '49894510', '49894510', '49894510', '4989442418'),
        "offsets": (162, 238, 423, 1335, 228),
    },
    "arm64": {
        "setup": "f90033e3 aa1b03e0 910183e1 9101a3e2",
        "ms": "f90043e3 aa1b03e0 910203e1 910223e2",
        "slots": (96, 128), "frames": ("a9b97bfd", "a9b07bfd", "a9ae7bfd"),
        "sources": ("cb1b0263",) * 4 + ("cb1b0283",),
        "loads": ("f94037e3", "f94047e3"),
        "destinations": ('f9000aa3', 'f9000ac3', 'f9000aa3', 'f9000ac3', 'f9000ea3'),
        "offsets": (160, 232, 344, 1076, 192),
    },
    "riscv64": {
        "setup": "f896 8566 188c 18b0",
        "ms": "e916 8566 090c 0930",
        "slots": (112, 144), "frames": ("7119", "716d", "7169"),
        "sources": ("419482b3",) * 4 + ("419902b3",),
        "loads": ("72e6", "62ea"),
        "destinations": ('0059b823', '005a3823', '0059b823', '005a3823', '0059bc23'),
        "offsets": (124, 176, 286, 912, 150),
    },
}

EMIT_FRAME = {"x86_64": "4883ec48", "arm64": "a9b87bfd", "riscv64": "7175"}

ABORT_CALLS = {
    "arm64": [
        [
            "libp2p_stream_data",
            556,
            "a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb",
            "cb1b0263 f90033e3 aa1b03e0 910183e1 9101a3e2",
            "d28000a3 f9003be3 aa1b03e0 910183e1 f9400782"
        ],
        [
            "libp2p_stream_ms",
            1240,
            "a9ae7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb",
            "cb1b0263 f90033e3 aa1b03e0 910183e1 9101a3e2",
            "d28000a3 f9003be3 aa1b03e0 910183e1 f9400782"
        ],
        [
            "libp2p_on_stream_write",
            156,
            "a9b87bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb",
            "cb1b0283 f90033e3 aa1b03e0 910183e1 9101a3e2",
            "d2800083 f9003be3 aa1b03e0 910183e1 f9400782"
        ],
        [
            "libp2p_gossip_rx",
            592,
            "a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb",
            "cb1b0263 f90033e3 aa1b03e0 910183e1 9101a3e2",
            "d28000a3 f9003be3 aa1b03e0 910183e1 f9400782"
        ],
        [
            "libp2p_q_opened",
            296,
            "a9b87bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb",
            "cb1b0283 f90033e3 aa1b03e0 910183e1 9101a3e2",
            "d2800083 f9003be3 aa1b03e0 910183e1 f9400782"
        ]
    ],
    "x86_64": [
        [
            "libp2p_stream_data",
            575,
            "53 55 4154 4155 4156 4157 4881ecc8000000",
            "4889d8 4c29f8 4889442420 4c89ff 488d742420 488d542428",
            "48c744243005000000 4c89ff 488d742420 498b5608"
        ],
        [
            "libp2p_stream_ms",
            1530,
            "53 55 4154 4155 4156 4157 4881ece8000000",
            "4889d8 4c29f8 4889442420 4c89ff 488d742420 488d542428",
            "48c744243005000000 4c89ff 488d742420 498b5608"
        ],
        [
            "libp2p_on_stream_write",
            154,
            "53 55 4154 4155 4156 4157 4883ec48",
            "4889e8 4c29f8 4889442420 4c89ff 488d742420 488d542428",
            "48c744243004000000 4c89ff 488d742420 498b5608"
        ],
        [
            "libp2p_gossip_rx",
            754,
            "53 55 4154 4155 4156 4157 4881ecc8000000",
            "4889d8 4c29f8 4889442420 4c89ff 488d742420 488d542428",
            "48c744243005000000 4c89ff 488d742420 498b5608"
        ],
        [
            "libp2p_q_opened",
            361,
            "53 55 4154 4155 4156 4157 4883ec48",
            "4889e8 4c29f8 4889442420 4c89ff 488d742420 488d542428",
            "48c744243004000000 4c89ff 488d742420 498b5608"
        ]
    ],
    "riscv64": [
        [
            "libp2p_stream_data",
            362,
            "716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee",
            "419482b3 f896 8566 188c 18b0",
            "4295 e116 8566 188c 008d3603"
        ],
        [
            "libp2p_stream_ms",
            472,
            "7169 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee",
            "419482b3 f896 8566 188c 18b0",
            "4295 e116 8566 188c 008d3603"
        ],
        [
            "libp2p_stream_ms",
            1046,
            "7169 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee",
            "419482b3 f896 8566 188c 18b0",
            "4295 e116 8566 188c 008d3603"
        ],
        [
            "libp2p_on_stream_write",
            116,
            "7175 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee",
            "419902b3 f896 8566 188c 18b0",
            "4291 e116 8566 188c 008d3603"
        ],
        [
            "libp2p_gossip_rx",
            414,
            "716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee",
            "419482b3 f896 8566 188c 18b0",
            "4295 e116 8566 188c 008d3603"
        ],
        [
            "libp2p_q_opened",
            212,
            "7175 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee",
            "419902b3 f896 8566 188c 18b0",
            "4291 e116 8566 188c 008d3603"
        ]
    ]
}

FIN_CALLS = {
    "arm64": {
        "libp2p_mux_end_frame": (
            "a9b87bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb",
            "cb1b0283 f90033e3 aa1b03e0 910183e1 9101a3e2", 160, "aa1403e0 f9400781 9101a3e2"),
    },
    "x86_64": {
        "libp2p_mux_end_frame": (
            "53 55 4154 4155 4156 4157 4883ec48",
            "4889e8 4c29f8 4889442420 4c89ff 488d742420 488d542428", 174, "4889ef 498b7608 488d542428"),
    },
    "riscv64": {
        "libp2p_mux_end_frame": (
            "7175 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee",
            "419902b3 f896 8566 188c 18b0", 118, "854a 008d3583 18b0"),
    },
}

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
        frame = (EMIT_FRAME[isa] if function in ("quic_emit", "stream_kill")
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
    for owner, (prologue, setup, offset, continuation) in FIN_CALLS[isa].items():
        start = HANDLE["linked_address"](runner, target, 1, nm, owner)
        index = locations[start]
        site = locations[start+offset]
        if ([x[1] for x in listing[index:index+len(prologue.split())]] != prologue.split() or
            [x[1] for x in listing[site-len(setup.split()):site]] != setup.split() or
            [x[1] for x in listing[site+1:site+4]] != continuation.split()):
            raise ValueError(f"{target}: {owner} frame or FIN argument setup differs")
        calls.append({"caller": owner, "address": start+offset, "input_slot": spec["slots"][0]})
    for owner, offset, prologue, setup, continuation in ABORT_CALLS[isa]:
        start = HANDLE["linked_address"](runner, target, 1, nm, owner)
        index = locations[start]
        site = locations[start + offset]
        if ([x[1] for x in listing[index:index+len(prologue.split())]] != prologue.split() or
            [x[1] for x in listing[site-len(setup.split()):site]] != setup.split() or
            [x[1] for x in listing[site+1:site+1+len(continuation.split())]] != continuation.split()):
            raise ValueError(f"{target}: {owner} frame or abort argument setup differs")
        calls.append({"caller": owner, "address": start+offset, "input_slot": 32 if isa == "x86_64" else spec["slots"][0]})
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
        raise ValueError(f"{target}: direct callers do not match the reviewed call sites")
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
