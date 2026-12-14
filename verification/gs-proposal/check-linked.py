#!/usr/bin/env python3
"""Bind each linked proposal image, literal table, and production caller."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy

ROOT = Path(__file__).resolve().parents[2]
WAKE = runpy.run_path(str(ROOT / "tests/verify/wake_at_linked_image.py"))
RELOCATION = runpy.run_path(
    str(ROOT / "verification/decay/check-linked.py"))["RELOCATION"]
LEAF = "libp2p_gs_proposal"
BRIDGE = "test_gs_proposal"
CALLERS = ("libp2p_stream_propose", "libp2p_stream_is_proposal")
CONSUMERS = ("libp2p_stream_ms_out", "libp2p_ms_is")
TABLE_OFFSETS = {"x86_64": 56, "arm64": 56, "riscv64": 64}
# The common saved-register encodings include all nonvolatile registers
# spilled by the core ABI. Each caller has its own stack allocation.
PROLOGUES = {
    "x86_64": ("53 55 4154 4155 4156 4157 4883ec38", "53 55 4154 4155 4156 4157 4883ec58"),
    "arm64": tuple(f"{first} 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb"
                   for first in ("a9b97bfd", "a9b77bfd")),
    "riscv64": tuple(f"{first} e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee"
                     for first in ("7119", "7135")),
}
EPILOGUES = {
    "x86_64": tuple(f"{first} 415f 415e 415d 415c 5d 5b c3"
                    for first in ("4883c438", "4883c458")),
    "arm64": tuple(f"a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 {stack} d65f03c0"
                   for stack in ("a8c77bfd", "a8c97bfd")),
    "riscv64": tuple(f"6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 {stack} 8082"
                     for stack in ("6109", "610d")),
}
# Leaf call offset, allocated frame, aligned output slot, leading setup,
# and consumption of the 15-byte protocol ID on the Gossipsub branch.
SITES = {
    "x86_64": (48, (56, 88), 40,
               ("4889fb", "488b8320010000", "4885c0"),
               ("752c", "7543"), "498dbf08020000 488db330010000 488d542428",
               ("488d742428 4889df ba0f000000", "488d742428 488dbb80000000 48c74424380f000000 488d542438 488d4c2440")),
    "arm64": (52, (112, 144), 96,
              ("aa0003f3", "f9409269"), ("b5000149", "b50001c9"),
              "91082360 9104c261 910183e2",
              ("910183e1 aa1303e0 d28001e2", "910183e1 91020260 d28001e9 f9003be9 9101c3e2 9101e3e3")),
    "riscv64": (48, (128, 160), 112,
                ("84aa", "1204b283"), ("00029f63", "02029463"),
                "208c8513 13048593 1890", ("188c 8526 463d", "188c 08048513 42bd e116 0110 0134")),
}
MS_IS_RESULT = {"x86_64": "488b442440", "arm64": "f9403fe0", "riscv64": "652a"}
EDGE = re.compile(r"^(?:callq?|bl|jal|jmpq?|b|j) (?:ra, )?(0x[0-9a-f]+)(?:\s|$)")


def linked_address(args, runner, name, size=1, vector=False):
    if not (vector and args.target.startswith("macos-")):
        return WAKE["linked_address"](runner, args.target, size, args.nm, name)
    link_map = runner.with_suffix(".map").read_text()
    objects = {int(idx): path for idx, path in re.findall(r"^\[\s*(\d+)\]\s+(.+)$", link_map, re.M)}
    found = re.findall(
        rf"^0x([0-9A-Fa-f]+)\s+0x([0-9A-Fa-f]+)\s+\[\s*(\d+)\]\s+_?{name}$", link_map, re.M)
    if len(found) != 1:
        raise ValueError(f"{runner}: expected one vector map symbol {name}")
    address, extent, owner = (int(value, fmt) for value, fmt in zip(found[0], (16, 16, 10)))
    if extent < size or Path(objects.get(owner, "")).name != "gs-proposal-test.o":
        raise ValueError(f"{runner}: wrong vector symbol extent or object for {name}")
    return address


def check_call(row, isa, target):
    address, raw, instruction = row
    if instruction.split()[0] not in {"call", "callq", "bl", "jal"}:
        raise ValueError(f"{address:#x}: expected a returning direct call")
    encoded = bytes.fromhex(raw)
    if isa != "x86_64":
        encoded = encoded[::-1]
    if RELOCATION["call_target"](isa, address, encoded) != target:
        raise ValueError(f"{address:#x}: signed call encoding resolves to a different target")


def check_image(args, runner, isa, image, table, vector=False):
    leaf = linked_address(args, runner, LEAF, len(image), vector)
    literal = leaf + TABLE_OFFSETS[isa]
    read = WAKE["text_bytes"]
    if leaf % 8 or read(runner, leaf, len(image), args.objdump) != image:
        raise ValueError(f"{runner}: linked proposal instructions differ from the model")
    if literal % 8 or read(runner, literal, len(table), args.objdump) != table:
        raise ValueError(f"{runner}: one or more linked 16-byte proposal literals differ")
    listing = WAKE["disassembly"](runner, args.objdump, isa)
    indices = {address: i for i, (address, _, _) in enumerate(listing)}
    observed = {address for address, _, op in listing
                if (match := EDGE.match(op)) and int(match[1], 16) == leaf}
    distance, frames, slot, entry, branches, setup, consumes = SITES[isa]
    starts = [linked_address(args, runner, owner, vector=vector) for owner in CALLERS]
    expected = {start + distance for start in starts}
    if vector:
        bridge = linked_address(args, runner, BRIDGE, vector=True)
        expected.add(bridge)
        if listing[indices[bridge]][2].split()[0] not in {"b", "j", "jmp", "jmpq"}:
            raise ValueError(f"{runner}: vector bridge is not a direct tail call")
    if observed != expected:
        raise ValueError(f"{runner}: unexpected proposal edge set {sorted(observed)}")
    for j, start in enumerate(starts):
        begin = indices[start]
        edge = indices[start + distance]
        prologue = PROLOGUES[isa][j].split() + list(entry) + [branches[j]] + setup.split()
        if [row[1] for row in listing[begin:edge]] != prologue or slot % 8 or slot + 16 > frames[j]:
            raise ValueError(f"{runner}: caller {CALLERS[j]} frame or arguments differ")
        check_call(listing[edge], isa, leaf)
        consume_end = edge + 1 + len(consumes[j].split())
        if [row[1] for row in listing[edge + 1:consume_end]] != consumes[j].split():
            raise ValueError(f"{runner}: caller {CALLERS[j]} uses a different output slot or extent")
        check_call(listing[consume_end], isa, linked_address(args, runner, CONSUMERS[j], vector=vector))
        if j == 1 and listing[consume_end + 1][1] != MS_IS_RESULT[isa]:
            raise ValueError(f"{runner}: caller did not load the aligned comparison result")
        restore = EPILOGUES[isa][j].split()
        ret = next(i for i in range(consume_end, len(listing)) if listing[i][2] in {"ret", "retq"})
        if [row[1] for row in listing[ret + 1 - len(restore):ret + 1]] != restore:
            raise ValueError(f"{runner}: caller {CALLERS[j]} restores a different frame")
    return {"runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
            "instructions_sha256": hashlib.sha256(image).hexdigest(),
            "literals_sha256": hashlib.sha256(table).hexdigest(),
            "literal_offset": TABLE_OFFSETS[isa], "caller_count": len(starts)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=WAKE["TARGETS"])
    parser.add_argument("--runner", required=True, type=Path)
    parser.add_argument("--vectors", required=True, type=Path)
    parser.add_argument("--model", required=True, type=Path)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    isa = args.target.split("-", 1)[1]
    model = json.loads(args.model.read_text())
    if set(model) != {*TABLE_OFFSETS, "table"} or len(model["table"]) != 48:
        raise ValueError("expected the three exact instruction images and 48-byte literal table")
    image, table = bytes(model[isa]), bytes(model["table"])
    print(json.dumps({"target": args.target,
                      "ordinary": check_image(args, args.runner, isa, image, table),
                      "vectors": check_image(args, args.vectors, isa, image, table, True)}, sort_keys=True))


if __name__ == "__main__":
    main()
