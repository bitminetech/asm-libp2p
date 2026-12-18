#!/usr/bin/env python3
"""Bind the event sizing routine, its sole production caller and adjacent edges."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy

ROOT = Path(__file__).resolve().parents[2]
WAKE = runpy.run_path(str(ROOT / "tests/verify/wake_at_linked_image.py"))
CHECK_ADDR = runpy.run_path(str(ROOT / "verification/check-addr/check-linked.py"))
ROOM = runpy.run_path(str(ROOT / "tests/verify/room_linked_image.py"))
LINK = runpy.run_path(str(ROOT / "verification/decay/check-linked.py"))
TARGETS = WAKE["TARGETS"]
ENTRY = "libp2p_event_room"
CALLER = "libp2p_step"
BRIDGE = "test_libp2p_event_room"
EDGE = re.compile(r"^(callq?|bl|jal|jmpq?|b|j) (?:ra, )?(0x[0-9a-f]+)(?:\s|$)")

# Caller-owned slot, exact loop guard and pointer setup, then result consumers.
SITES = {
    "arm64": (112, 96, 352, "eb1802ff 540002c2 aa1b03e0 aa1703e1 910183e2",
              "f94033fa f9400780 91008381 910183e2", "f94033e0 eb1a001f 540000e3 aa1703e0",
              372, 392, 412),
    "x86_64": (56, 24, 320, "488b3c24 483b7c2408 7356 4889fe 4c89ff 488d542418",
               "498b7e08 498d7620 488d542420", "488b442420 483b442418 721b 488b3c24",
               338, 359, 382),
    "riscv64": (128, 112, 256, "056af063 8566 85d6 1890",
                "7c46 008d3503 020d0593 1890", "7546 01856a63 8556",
                272, 284, 298),
}

FRAME_PREFIX = {
    "arm64": "a9b97bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb",
    "x86_64": "53 55 4154 4155 4156 4157 4883ec38",
    "riscv64": "7119 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee",
}

FRAME_RESTORE = {
    "arm64": "a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8c77bfd d65f03c0",
    "x86_64": "4883c438 415f 415e 415d 415c 5d 5b c3",
    "riscv64": "6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6109 8082",
}


# Independently decode each exact x86 encoding, including operand widths and branch targets.
X86_DECODE = (
    (0, "mov rcx, qword ptr [rsi + 0x8]"),
    (4, "cmp rcx, 0x18"),
    (8, "jne", 50),
    (10, "mov r9, qword ptr [rdi + 0x5e0]"),
    (17, "add r9, rdi"),
    (20, "mov r10, qword ptr [r9]"),
    (23, "sub r10, 0x18"),
    (27, "sub r10, qword ptr [r9 + 0x10]"),
    (31, "xor r8d, r8d"),
    (34, "mov rcx, -0x1"),
    (41, "cmp r10, qword ptr [rsi]"),
    (44, "cmovb r8, rcx"),
    (48, "jmp", 128),
    (50, "cmp rcx, 0x4"),
    (54, "jne", 70),
    (56, "mov r8, qword ptr [rsi + 0x18]"),
    (60, "shl r8, 0x4"),
    (64, "add r8, 0x40"),
    (68, "jmp", 128),
    (70, "cmp rcx, 0x15"),
    (74, "jne", 96),
    (76, "mov r8, qword ptr [rdi + 0x538]"),
    (83, "shl r8, 0x4"),
    (87, "add r8, 0x120"),
    (94, "jmp", 128),
    (96, "cmp rcx, 0x6"),
    (100, "je", 122),
    (102, "cmp rcx, 0x3"),
    (106, "je", 122),
    (108, "cmp rcx, 0x8"),
    (112, "je", 122),
    (114, "mov r8d, 0x400"),
    (120, "jmp", 128),
    (122, "mov r8d, 0x4000"),
    (128, "mov qword ptr [rdx], r8"),
    (131, "xor eax, eax"),
    (133, "ret"),
)


def x86_decode(entry, extent, listing):
    rows = [(pc - entry, op.split(" #", 1)[0]) for pc, _, op in listing if entry <= pc < entry + extent]
    if [offset for offset, _ in rows] != [entry[0] for entry in X86_DECODE]:
        raise ValueError("x86 linked instruction boundaries differ from the model")
    for (offset, operation), (_, expected, *branch) in zip(rows, X86_DECODE):
        if branch:
            parts = operation.split()
            if parts and parts[0] == "jmpq":
                parts[0] = "jmp"
            if len(parts) < 2 or parts[0] != expected or int(parts[1], 16) != entry + branch[0]:
                raise ValueError(f"x86 linked branch differs at {offset:#x}: {operation}")
        else:
            # LLVM may print small immediates in decimal or hexadecimal.
            canonical = re.sub(r"(?<![a-z0-9_])-?(?:0x[0-9a-f]+|[0-9]+)\b",
                               lambda match: hex(int(match[0], 0)), operation)
            if canonical.removesuffix("q") != expected:
                raise ValueError(f"x86 linked operands differ at {offset:#x}: {operation}")


def address(args, runner, name, size=1, vector=False):
    if not (vector and args.target.startswith("macos-")):
        return WAKE["linked_address"](runner, args.target, size, args.nm, name)
    link_map = runner.with_suffix(".map").read_text()
    objects = {int(idx): path for idx, path in re.findall(r"^\[\s*(\d+)\]\s+(.+)$", link_map, re.M)}
    entries = re.findall(
        rf"^0x([0-9A-Fa-f]+)\s+0x([0-9A-Fa-f]+)\s+\[\s*(\d+)\]\s+_?{name}$", link_map, re.M)
    if len(entries) != 1:
        raise ValueError(f"{runner}: expected one map definition of {name}")
    location, extent, index = (int(value, radix) for value, radix in zip(entries[0], (16, 16, 10)))
    if extent < size or Path(objects.get(index, "")).name != "event-room-test.o":
        raise ValueError(f"{runner}: unexpected vector object for {name}")
    return location


def linked(args, runner, isa, model, vector=False):
    entry = address(args, runner, ENTRY, len(model), vector)
    if WAKE["text_bytes"](runner, entry, len(model), args.objdump) != model:
        raise ValueError(f"{runner}: linked sizing bytes differ from the model")
    public_symbol = "_" + CALLER if args.target.startswith("macos-") else CALLER
    caller = address(args, runner, public_symbol, vector=vector)
    listing = WAKE["disassembly"](runner, args.objdump, isa)
    if isa == "x86_64":
        x86_decode(entry, len(model), listing)
    index = {location: i for i, (location, _, _) in enumerate(listing)}
    frame, slot, displacement, setup, before_room, dispatch, room_offset, event_offset, defer_offset = SITES[isa]
    expected = {caller + displacement}
    if vector:
        bridge = address(args, runner, BRIDGE, vector=True)
        expected.add(bridge)
        if listing[index[bridge]][2].split()[0] not in {"b", "j", "jmp", "jmpq"}:
            raise ValueError(f"{runner}: vector bridge is not a tail call")

    observed = {location for location, _, op in listing
                if (match := EDGE.match(op)) and int(match[2], 16) == entry}
    if observed != expected:
        raise ValueError(f"{runner}: unexpected sizing edge set {sorted(observed)}")

    start = index[caller]
    prologue = FRAME_PREFIX[isa].split()
    restore = FRAME_RESTORE[isa].split()
    if [row[1] for row in listing[start:start + len(prologue)]] != prologue or slot % 8 or slot + 8 > frame:
        raise ValueError(f"{runner}: caller frame differs")
    return_site = next(i for i in range(start, len(listing)) if listing[i][2] in {"ret", "retq"})
    if [row[1] for row in listing[return_site - len(restore) + 1:return_site + 1]] != restore:
        raise ValueError(f"{runner}: caller restoration differs")
    call = index[caller + displacement]
    room_call = index[caller + room_offset]
    event_call = index[caller + event_offset]
    before = setup.split()
    if [row[1] for row in listing[call - len(before):call]] != before:
        raise ValueError(f"{runner}: event and state arguments or output slot differ")
    if [row[1] for row in listing[call + 1:room_call]] != before_room.split():
        raise ValueError(f"{runner}: result is not preserved across the available-room call")
    if [row[1] for row in listing[room_call + 1:event_call]] != dispatch.split():
        raise ValueError(f"{runner}: event admission does not consume the checked room result")
    if f"0x{caller + defer_offset:x}" not in listing[event_call - 2][2].split():
        raise ValueError(f"{runner}: insufficient capacity does not defer the current event")
    for position, destination in ((call, entry),
                                  (room_call, address(args, runner, ROOM["LEAF"], vector=vector)),
                                  (event_call, address(args, runner, "libp2p_event", vector=vector))):
        encoded = bytes.fromhex(listing[position][1])
        if isa != "x86_64":
            encoded = encoded[::-1]
        if LINK["RELOCATION"]["call_target"](isa, listing[position][0], encoded) != destination:
            raise ValueError(f"{runner}: resolved sizing or dispatch call target differs")

    result = {
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "image_sha256": hashlib.sha256(model).hexdigest(),
        "caller_offset": displacement,
        "result_slot": slot,
    }
    if not vector:
        room = address(args, runner, ROOM["LEAF"])
        edges = ROOM["check_callers"](runner, args.target, isa, room, args.nm, listing)
        result["room_edges"] = len(edges)
        def portable_symbol(owner):
            return "_" + owner if args.target.startswith("macos-") and owner == "libp2p_step" else owner
        owners = {owner: address(args, runner, portable_symbol(owner)) for owner in WAKE["CALLERS"]}
        wake = address(args, runner, "libp2p_wake_at")
        result["wake_edges"] = len(WAKE["direct_calls"](runner, args.objdump, isa, wake, owners))
        check_addr = address(args, runner, CHECK_ADDR["LEAF"])
        check_addr_size = {"arm64": 40, "x86_64": 27, "riscv64": 26}[isa]
        result["check_addr_edges"] = len(CHECK_ADDR["check_caller"](
            runner, args.target, isa, check_addr, check_addr_size, args.nm, listing))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--runner", type=Path, required=True)
    parser.add_argument("--vectors", type=Path, required=True)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    _, isa = args.target.split("-", 1)
    models = json.loads(args.model.read_text())
    if set(models) != {"arm64", "x86_64", "riscv64"}:
        raise ValueError("expected exact images for the three supported ISAs")
    expected = bytes(models[isa])
    print(json.dumps({
        "target": args.target,
        "ordinary": linked(args, args.runner, isa, expected),
        "vectors": linked(args, args.vectors, isa, expected, True),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
