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
CALLERS = ("libp2p_stream_propose", "libp2p_stream_ms")
CONSUMERS = ("libp2p_stream_ms_out", "libp2p_stream_is_proposal")
TABLE_OFFSETS = {"x86_64": 56, "arm64": 56, "riscv64": 64}
# The common saved-register encodings include all nonvolatile registers
# spilled by the core ABI. Each caller has its own stack allocation.
PROLOGUES = {
    "x86_64": ("53 55 4154 4155 4156 4157 4883ec48", "53 55 4154 4155 4156 4157 4881ece8000000"),
    "arm64": tuple(f"{first} 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb"
                   for first in ("a9b87bfd", "a9ae7bfd")),
    "riscv64": tuple(f"{first} e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee"
                     for first in ("7175", "7169")),
}
EPILOGUES = {
    "x86_64": tuple(f"{first} 415f 415e 415d 415c 5d 5b c3"
                    for first in ("4883c448", "4881c4e8000000")),
    "arm64": tuple(f"a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 {stack} d65f03c0"
                   for stack in ("a8c87bfd", "a8d27bfd")),
    "riscv64": tuple(f"6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 {stack} 8082"
                     for stack in ("6149", "6155")),
}
# Leaf call offset, allocated frame, aligned output slot, leading setup,
# and consumption of the 15-byte protocol ID on the Gossipsub branch.
SITES = {
    "x86_64": (48, (72, 232), 40,
               ("4889fb", "488b8320010000", "4885c0"),
               ("7547", "7543"), "498dbf08020000 488db330010000 488d542428",
               ("488d742428 4889df ba0f000000 4c29ff 48897c2438 4889542440 4889f2 4c89ff 488d742438", "488d742428 488dbb80000000 48c74424380f000000 488d542438 488d4c2440")),
    "arm64": (52, (128, 288), 96,
              ("aa0003f3", "f9409269"), ("b5000209", "b50001c9"),
              "91082360 9104c261 910183e2",
              ("910183e1 aa1303e0 d28001e2 cb1b0009 a9070be9 aa0103e2 aa1b03e0 9101c3e1", "910183e1 91020260 d28001e9 f9003be9 9101c3e2 9101e3e3")),
    "riscv64": (48, (144, 304), 112,
                ("84aa", "1204b283"), ("02029863", "02029463"),
                "208c8513 13048593 1890", ("188c 8526 463d 419502b3 e116 e532 862e 8566 010c", "188c 08048513 42bd e116 0110 0134")),
}
# In stream_ms the compact ID record holds a length word and 16 bytes from the leaf.
STREAM_SELECTION = {
    "arm64": (168, "f9409269 b5000129 91082360 9104c261 9101a3e2",
        "d28001c9 f90033e9 910183e0 14000005 f9409a6a d280110b 9b0b2549 8b090360 91022261 9101e3e2"),
    "x86_64": (209, "488b8320010000 4885c0 7528 498dbf08020000 488db330010000 488d542430",
        "48c74424280e000000 488d7c2428 eb12 48698b3001000088000000 4801c8 498d3c07 488db388000000 488d542440"),
    "riscv64": (150, "1204b283 00029d63 208c8513 13048593 18b0",
        "42b9 f896 1888 a811 1304b303 08800393 02730333 929a 005c8533 08848593 0130"),
}
PROPOSAL_RESULT = {"x86_64": "488b442440", "arm64": "f9403fe0", "riscv64": "652a"}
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
    offset, select, compare = STREAM_SELECTION[isa]
    expected = {starts[0] + distance, starts[1] + offset}
    if vector:
        bridge = linked_address(args, runner, BRIDGE, vector=True)
        expected.add(bridge)
        if listing[indices[bridge]][2].split()[0] not in {"b", "j", "jmp", "jmpq"}:
            raise ValueError(f"{runner}: vector bridge is not a direct tail call")
    if observed != expected:
        raise ValueError(f"{runner}: unexpected proposal edge set {sorted(observed)}")
    for j, start in enumerate(starts):
        begin = indices[start]
        edge = indices[start + (offset if j else distance)]
        prologue = PROLOGUES[isa][j].split() + [entry[0]]
        args_setup = select.split() if j else list(entry[1:]) + [branches[0]] + setup.split()
        first = edge - len(args_setup)
        output = slot + 8 if j else slot
        if ([row[1] for row in listing[begin:begin + len(prologue)]] != prologue
                or [row[1] for row in listing[first:edge]] != args_setup
                or (not j and first != begin + len(prologue))
                or output % 8 or output + 16 > frames[j]):
            raise ValueError(f"{runner}: caller {CALLERS[j]} frame or arguments differ")
        check_call(listing[edge], isa, leaf)
        use = (compare if j else consumes[0]).split()
        consume_end = edge + 1 + len(use)
        if [row[1] for row in listing[edge + 1:consume_end]] != use:
            raise ValueError(f"{runner}: caller {CALLERS[j]} uses a different output slot or extent")
        check_call(listing[consume_end], isa, linked_address(args, runner, CONSUMERS[j], vector=vector))
        if j == 1 and listing[consume_end + 1][1] != PROPOSAL_RESULT[isa]:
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
