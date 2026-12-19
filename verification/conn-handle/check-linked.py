#!/usr/bin/env python3
"""Check the exact linked ConnHandle wrapper, callee, and six incoming calls."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[2]
HANDLE = runpy.run_path(str(ROOT / "tests/verify/handle_linked_image.py"))
RELOCATION = runpy.run_path(str(ROOT / "verification/mplex-header/check-linked.py"))
SYMBOL = "libp2p_conn_handle"
CALLERS = ("conn_close", "drain_conn", "quic_gather", "drain")

# Caller frames and the portable setup/copy sequences. Addresses are
# function-relative. Each branch is re-encoded to its actual destination.
DRAIN_FRAME = {"x86_64": "4881ecd8000000", "arm64": "a9af7bfd", "riscv64": "712d"}

CLOSE = {'arm64': ([108, 120], 'cb1b0263 f90033e3 aa1b03e0 910183e1 9101a3e2', 'aa1303e0 f9400781 9101a3e2', 96), 'x86_64': ([95, 127], '4889d8 4c29f8 4889442420 4c89ff 488d742420 488d542428', '4889df 498b7608 488d542428', 32), 'riscv64': ([88, 106], '419482b3 f896 8566 188c 18b0', '8526 008d3583 18b0', 112)}

PORTABLE_CLOSE = {'arm64': ('a9bc7bfd 910003fd f9000be0 f9000fe2 f90013e3 f9001fe1 f9400424 8b000084 f9400085 d360fca5 d10004a5 f10018bf 540002e2', 108, 'f9400be0 f9401fe1 91002021 f9400024 8b000084 f9400085 d3607ca5 d360fca5 d28000e6 d3607cc6 8b0600a5 f9000085 9100c3e2', 'f9400be0 f9401fe1 f9400424 8b040000 f9400fe1 9100c3e2'), 'x86_64': ('4883ec48 48897c2410 4889542418 48894c2420 4889742438 4c8b4608 4901f8 4d8b08 49c1e920 4983e901 4983f906 735f', 106, '488b7c2410 488b742438 4883c608 4c8b06 4901f8 4d8b08 49c1e120 49c1e920 49c7c207000000 49c1e220 4d01d1 4d8908 488d542430', '488b7c2410 488b742438 4c8b4608 4c01c7 488b742418 488d542430'), 'riscv64': ('fc010113 00113423 00a13823 00c13c23 02d13023 02b13c23 0085b703 00a70733 00073783 0207d793 fff78793 00600293 0457fe63', 108, '01013503 03813583 00858593 0005b703 00a70733 00073783 02079793 0207d793 00700813 02081813 010787b3 00f73023 03010613', '01013503 03813583 0085b703 00e50533 01813583 03010613')}

SITES = {
    "x86_64": {
        "setup": "4c29f8 4889442428 4c89ff 488d742428 488d542430",
        "quic": "4c29f8 4889442448 4c89ff 488d742448 488d542450",
        "slots": (40, 72), "frames": ("4883ec38", "4881ecc8000000", "4881ece8000000"),
        "sources": ("4889d8", "4889d8", "4889d8"),
        "loads": ("488b442430", "488b442450"),
        "destinations": ("48894510", "48894510", "4989442410"),
        "offsets": (0x94, 0x444, 0xba),
    },
    "arm64": {
        "setup": "f90033e3 aa1b03e0 910183e1 9101a3e2",
        "quic": "f90043e3 aa1b03e0 910203e1 910223e2",
        "slots": (96, 128), "frames": ("a9b97bfd", "a9b07bfd", "a9ae7bfd"),
        "sources": ("cb1b0263", "cb1b0263", "cb1b0263"),
        "loads": ("f94037e3", "f94047e3"),
        "destinations": ("f9000a83", "f9000a83", "f9000aa3"),
        "offsets": (0xa8, 0x3e8, 0xa0),
    },
    "riscv64": {
        "setup": "f896 8566 188c 18b0",
        "quic": "e916 8566 090c 0930",
        "slots": (112, 144), "frames": ("7119", "716d", "7169"),
        "sources": ("419482b3", "419482b3", "419482b3"),
        "loads": ("72e6", "62ea"),
        "destinations": ("00593823", "00593823", "005b3823"),
        "offsets": (0x84, 0x282, 0x84),
    },
}

X86 = (
    (0, "sub rsp, 0x38"), (4, "mov rax, qword ptr [rsi]"),
    (7, "mov qword ptr [rsp + 0x20], rax"), (12, "mov rax, qword ptr [rdi + 0x510]"),
    (19, "mov qword ptr [rsp + 0x28], rax"), (24, "movabs rax, 0x1b1fb1fb2"),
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
        match = int(function == "quic_gather")
        frame_class = 2 if match else int(function not in ("conn_close", "drain"))
        frame = DRAIN_FRAME[isa] if function == "drain_conn" else spec["frames"][frame_class]
        saved = HANDLE["SAVED"][isa].split()
        prologue = saved + [frame] if isa == "x86_64" else [frame] + saved
        if function == "conn_close":
            prologue = PORTABLE_CLOSE[isa][0].split()
        if [row[1] for row in listing[index:index + len(prologue)]] != prologue:
            raise ValueError(f"{target}: {owner} caller frame differs")
        if function == "conn_close":
            _, offset, before, after = PORTABLE_CLOSE[isa]
            prefix, suffix = before.split(), after.split()
            call_address = start + offset
            slot = None  # second input word, not a stack slot
        elif function == "drain":
            offsets, before, after, slot = CLOSE[isa]
            prefix, suffix = before.split(), after.split()
            call_address = start + offsets[int(function == "drain")]
        else:
            prefix = [spec["sources"][i], *spec["quic" if match else "setup"].split()]
            suffix = [spec["loads"][match], spec["destinations"][i]]
            call_address = start + spec["offsets"][i]
            slot = spec["slots"][match]
        at_call = locations[call_address]
        if ([row[1] for row in listing[at_call - len(prefix):at_call]] != prefix or
            [row[1] for row in listing[at_call + 1:at_call + 1 + len(suffix)]] != suffix):
            raise ValueError(f"{target}: {owner} pointer setup or result copy differs")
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
        raise ValueError(f"{target}: direct callers do not match the six reviewed call sites")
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
