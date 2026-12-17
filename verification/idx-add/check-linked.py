#!/usr/bin/env python3
"""Bind the reviewed leaf and both incoming calls to the linked images."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess

shared = runpy.run_path(str(Path(__file__).resolve().parents[2] / "tests/verify/wake_at_linked_image.py"))
ROOT, TARGETS = shared["ROOT"], shared["TARGETS"]
linked_address = shared["linked_address"]
text_bytes = shared["text_bytes"]
disassembly = shared["disassembly"]
call_target = runpy.run_path(str(ROOT / "verification/mplex-header/check-linked.py"))["call_target"]
ENTRY = "libp2p_idx_add"
BRANCH = re.compile(r"^(callq?|bl|jal|j|jmpq?|b) (?:ra, )?(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 22, "x86_64": 25, "riscv64": 27}

# SeenAdd forwards request[8:32]. McPut stages the three words on its stack.
SEEN = "libp2p_seen_add"
CACHE = "libp2p_mc_put"
CALLS = {
    "arm64": (
        (SEEN, 48, 8, 84, "a9bd7bfd", "f9400be0 f9400fe1 f9400024 8b040000 91002021", "f9400be0 f9400fe1 f94013e2"),
        (CACHE, 288, 96, 548, "a9ae7bfd",
         "f942c360 8b000360 f942bf61 d37ff821 a9060fe1 f9003bf8 910183e1", "f9430769 91000529"),
    ),
    "x86_64": (
        (SEEN, 40, 8, 79, "4883ec28", "e891c00000 488b3c24 488b742408 48033e 4883c608", "488b3c24 488b742408 488b542410"),
        (CACHE, 232, 40, 649, "4881ece8000000",
         "498bbf80050000 4c01ff 498bb778050000 48d1e6 4889742428 48894c2430 488b542408 4889542438 488d742428",
         "498b8708060000 48ffc0"),
    ),
    "riscv64": (
        (SEEN, 48, 8, 80, "fd010113", "00813503 01013583 0005b703 00e50533 00858593", "00813503 01013583 01813603"),
        (CACHE, 304, 112, 350, "7169",
         "580cb503 9566 578cb583 0586 f8ae fcb6 e15a 188c", "608cb283 0285"),
    ),
}


def caller_edge(runner, target, isa, leaf, length, nm, listing):
    indices = {address: index for index, (address, _, _) in enumerate(listing)}
    expected = {}
    for symbol, frame, slot, offset, prologue, setup, continuation in CALLS[isa]:
        caller = linked_address(runner, target, 1, nm, symbol)
        entry = indices[caller] + (6 if symbol == CACHE and isa == "x86_64" else 0)
        extent = 120 if symbol == SEEN else frame
        if listing[entry][1] != prologue or slot % 8 != 0 or slot + 24 > extent:
            raise ValueError(f"{runner}: changed local frame of {symbol}")
        expected[caller + offset] = (symbol, frame, slot, offset, setup.split(), continuation.split())

    edges = []
    for index, (address, encoding, operation) in enumerate(listing):
        if leaf <= address < leaf + length:
            continue
        branch = BRANCH.match(operation)
        if not branch or not leaf <= int(branch[2], 16) < leaf + length:
            continue
        if int(branch[2], 16) != leaf or branch[1] not in CALL_OPS or address not in expected:
            raise ValueError(f"{runner}: unexpected branch into {ENTRY} at {address:#x}")
        size = 5 if isa == "x86_64" else 4
        encoded = bytes.fromhex(encoding)
        encoded = encoded if isa == "x86_64" else encoded[::-1]
        if len(encoded) != size or call_target(isa, address, encoded) != leaf:
            raise ValueError(f"{runner}: encoded call at {address:#x} does not reach {ENTRY}")
        symbol, frame, slot, offset, setup, continuation = expected.pop(address)
        before = [row[1] for row in listing[index - len(setup):index]]
        after = [row[1] for row in listing[index + 1:index + 1 + len(continuation)]]
        if before != setup or after != continuation:
            raise ValueError(f"{runner}: changed {symbol} request setup or continuation")
        edges.append({"caller": symbol, "offset": offset, "frame": frame,
                      "request_offset": slot, "request_base": "request" if symbol == SEEN else "stack",
                      "setup": setup, "continuation": continuation})
    if expected:
        raise ValueError(f"{runner}: missing the original calls to {ENTRY}")
    return edges


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "idx-add-test.o":
            raise ValueError(f"{runner}: expected one map definition of {symbol} in the vector object")
        return int(found[0][0], 16)
    symbols = subprocess.check_output([nm, "--defined-only", str(runner)], text=True)
    found = re.findall(r"^([0-9a-fA-F]+)\s+[tT]\s+" + re.escape(symbol) + r"$",
                       symbols, re.M)
    if len(found) != 1:
        raise ValueError(f"{runner}: expected one definition of {symbol}")
    return int(found[0], 16)


def check_vector_entry(runner, system, isa, model, nm, objdump):
    leaf = vector_address(runner, system, nm, ENTRY)
    entry = vector_address(runner, system, nm, "_test_idx_add" if system == "macos" else "test_idx_add")
    if text_bytes(runner, leaf, len(model), objdump) != model:
        raise ValueError(f"{runner}: vector executable has different {ENTRY} bytes")
    instructions = disassembly(runner, objdump, isa, f"--start-address={entry:#x}",
                               f"--stop-address={entry + 8:#x}")
    branch = BRANCH.match(instructions[0][2]) if instructions and instructions[0][0] == entry else None
    if not branch or branch[1] not in {"b", "j", "jmp", "jmpq"} or int(branch[2], 16) != leaf:
        raise ValueError(f"{runner}: direct test must tail-branch to {ENTRY}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--runner", type=Path)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--vectors-runner", type=Path, required=True)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    system, isa = args.target.split("-", 1)
    runner = args.runner or ROOT / "build" / args.target / ("runner.exe" if system == "windows" else "runner")
    images = json.loads(args.model.read_text())
    if set(images) != set(CALLS):
        raise ValueError("expected three independently pinned images")
    image = bytes(images[isa])
    leaf = linked_address(runner, args.target, len(image), args.nm, ENTRY)
    if text_bytes(runner, leaf, len(image), args.objdump) != image:
        raise ValueError(f"{runner}: linked bytes disagree with {ENTRY}'s reviewed image")
    check_vector_entry(args.vectors_runner, system, isa, image, args.nm, args.objdump)
    listing = disassembly(runner, args.objdump, isa)
    decoded = tuple(op for address, _, op in listing if leaf <= address < leaf + len(image))
    if len(decoded) != LENGTHS[isa]:
        raise ValueError(f"{runner}: unexpected decoded instructions {decoded}")
    print(json.dumps({
        "target": args.target, "entry": ENTRY, "address": leaf,
        "image_bytes": len(image), "decoded_instructions": len(decoded),
        "image_sha256": hashlib.sha256(image).hexdigest(),
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "vectors_sha256": hashlib.sha256(args.vectors_runner.read_bytes()).hexdigest(),
        "calls": caller_edge(runner, args.target, isa, leaf, len(image), args.nm, listing),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
