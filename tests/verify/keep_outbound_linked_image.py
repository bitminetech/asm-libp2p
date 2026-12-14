#!/usr/bin/env python3
"""Bind the reviewed retention and lookup images to their actual linked edges."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy

lookup = runpy.run_path(str(Path(__file__).with_name("list_outbound_linked_image.py")))
TARGETS = lookup["TARGETS"]
ENTRY = "libp2p_keep_outbound"
CALLER = "libp2p_mesh_maintain"
WRAPPER = "test_libp2p_keep_outbound"
VECTOR_OBJECT = "keep-outbound-test.o"
CALL = re.compile(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?: |$)")
JUMP = re.compile(r"^(?:jmpq?|b|j|jal) (?:zero, )?(0x[0-9a-f]+)(?: |$)")

# Caller offset, frame allocation and descriptor offset, exact setup and continuation.
CALLER_WINDOWS = {
    "arm64": (464, "a9b67bfd", 160, 96,
              "f9417779 f9418b69 a9065bf9 f9003be9 aa1503e0 910183e1 aa1b03e2",
              "aa1903f7 eb1602ff"),
    "x86_64": (558, "53 55 4154 4155 4156 4157 4883ec68", 104, 32,
               "498b87e8020000 4889442410 4889442420 4c896c2428 498b8f10030000 "
               "48894c2430 4c89e7 488d742420 4c89fa",
               "488b442410 48890424"),
    "riscv64": (330, "7171", 176, 112,
                "2e8cbb83 310cb283 f8de fcd2 e116 854e 188c 8666",
                "8ade 034af663"),
}


def vector_macos_address(runner, symbol, length):
    link_map = runner.with_suffix(".map").read_text()
    objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", link_map, re.M))
    if symbol == WRAPPER:
        symbol = "_" + symbol
    rows = re.findall(r"^0x([0-9a-fA-F]+)\s+0x([0-9a-fA-F]+)\s+\[\s*(\d+)\]\s+"
                      + re.escape(symbol) + r"$", link_map, re.M)
    if len(rows) != 1:
        raise ValueError(f"{runner}: expected one vector definition of {symbol}")
    address, extent, owner = rows[0]
    if int(extent, 16) < length or Path(objects.get(owner, "")).name != VECTOR_OBJECT:
        raise ValueError(f"{runner}: incorrect vector object or extent for {symbol}")
    return int(address, 16)


def check(args, runner, images, vector=False):
    isa = args.target.split("-", 1)[1]
    keep_image, lookup_image = images
    listing = lookup["disassembly"](runner, args.objdump, isa)
    at = {address: index for index, (address, _, _) in enumerate(listing)}

    def locate(symbol, length):
        if vector and args.target.startswith("macos-"):
            return vector_macos_address(runner, symbol, length)
        return lookup["linked_address"](runner, args.target, length, args.nm, symbol)

    def match_image(symbol, image):
        address = locate(symbol, len(image))
        if lookup["text_bytes"](runner, address, len(image), args.objdump) != image:
            raise ValueError(f"{runner}: changed reviewed image for {symbol}")
        return address

    leaf = match_image(ENTRY, keep_image)
    callee = match_image(lookup["LEAF"], lookup_image)
    offset, prologue, frame, slot, lead, trail = CALLER_WINDOWS[isa]
    caller = locate(CALLER, offset + 1)
    if slot % 8 or slot + 24 > frame:
        raise ValueError(f"{runner}: invalid descriptor extent in registered frame")
    words = prologue.split()
    if [row[1] for row in listing[at[caller]:at[caller] + len(words)]] != words:
        raise ValueError(f"{runner}: wrong caller frame")
    calls = {address for address, _, operation in listing
             if (match := CALL.match(operation)) and int(match[1], 16) == leaf}
    if calls != {caller + offset}:
        raise ValueError(f"{runner}: wrong inbound retention calls")
    position = at[caller + offset]
    before, after = lead.split(), trail.split()
    if ([row[1] for row in listing[position - len(before):position]] != before or
            [row[1] for row in listing[position + 1:position + 1 + len(after)]] != after):
        raise ValueError(f"{runner}: changed aligned descriptor setup or prune continuation")

    callee_calls = {address for address, _, operation in listing
                    if (match := CALL.match(operation)) and int(match[1], 16) == callee}
    expected = {leaf + displacement for displacement in lookup["FRAMES"][isa][3]}
    if callee_calls != expected:
        raise ValueError(f"{runner}: wrong outbound lookup calls")
    if vector:
        match = JUMP.match(listing[at[locate(WRAPPER, 1)]][2])
        if not match or int(match[1], 16) != leaf:
            raise ValueError(f"{runner}: vector entry does not tail-call the checked retention body")
    return {"target": args.target, "entry": ENTRY, "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
            "image_sha256": hashlib.sha256(keep_image).hexdigest(),
            "lookup_sha256": hashlib.sha256(lookup_image).hexdigest(),
            "caller": [CALLER, offset, frame, slot],
            "lookup_calls": sorted(address - leaf for address in callee_calls)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--runner", type=Path, required=True)
    parser.add_argument("--vectors", type=Path)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    model = json.loads(args.model.read_text())
    if set(model) != set(CALLER_WINDOWS):
        raise ValueError("expected the reviewed retention and lookup images for all three ISAs")
    images = tuple(map(bytes, model[args.target.split("-", 1)[1]]))
    if len(images) != 2 or not all(images):
        raise ValueError("expected two non-empty reviewed linked images")
    receipt = {"target": args.target, "ordinary": check(args, args.runner, images)}
    if args.vectors:
        receipt["vectors"] = check(args, args.vectors, images, vector=True)
    print(json.dumps(receipt, sort_keys=True))


if __name__ == "__main__":
    main()
