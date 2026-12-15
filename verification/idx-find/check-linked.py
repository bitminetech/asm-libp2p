#!/usr/bin/env python3
"""Bind index lookup, both callers and the direct vector runner."""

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
ENTRY = "libp2p_idx_find"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 36, "x86_64": 32, "riscv64": 35}

SEEN = {
    "arm64": (12, 144, "a9be7bfd 910003fd a9010be1",
        "97ffffd9 a9410be1 f9400049 f940082a f9400c2b b100053f 9b0b2929 9a8903e9 f9000049 a8c27bfd d65f03c0"),
    "x86_64": (13, 112, "4883ec18 48893424 4889542408",
        "e87effffff 488b3424 488b542408 488b0a 4c8b4618 4c0fafc1 4c034610 4883f9ff 4c0f44c0 4c8902 4883c418 c3"),
    "riscv64": (8, 112, "1101 e006 e42e e832",
        "f89ff0ef 65a2 6642 00063283 0185b303 02530333 0105b383 931e 0285 005032b3 02530333 00663023 6082 6105 8082"),
}


MESSAGE = {
    "arm64": (12, 1792, "a9be7bfd 910003fd a9010be1",
        "97fffe3d a9410be1 f9400049 f940082a f9400c2b b100053f 9b0b2929 9a8903e9 f9000049 a8c27bfd d65f03c0"),
    "x86_64": (13, 1824, "4883ec18 48893424 4889542408",
        "e8cef8ffff 488b3424 488b542408 488b0a 4c8b4618 4c0fafc1 4c034610 4883f9ff 4c0f44c0 4c8902 4883c418 c3"),
    "riscv64": (8, 1440, "1101 e006 e42e e832",
        "a59ff0ef 65a2 6642 00063283 0185b303 02530333 0105b383 931e 0285 005032b3 02530333 00663023 6082 6105 8082"),
}


def caller_edge(runner, target, isa, leaf, length, nm, listing):
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    expected = {}
    for caller, images in (("libp2p_seen_find", SEEN), ("libp2p_mc_find", MESSAGE)):
        start = linked_address(runner, target, 1, nm, caller)
        offset, distance, before, after = images[isa]
        seq = (before + " " + after).split()
        at = positions[start]
        if start - leaf != distance or [row[1] for row in listing[at:at + len(seq)]] != seq:
            raise ValueError(f"{runner}: changed cache lookup caller {caller}")
        expected[start + offset] = dict(caller=caller, offset=offset, frame=32,
                                        setup=before.split(), result=after.split()[1:], target=ENTRY)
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
        edges.append(expected.pop(address))
    if expected:
        raise ValueError(f"{runner}: missing the original calls to {ENTRY}")
    return edges


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "idx-find-test.o":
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
    entry = vector_address(runner, system, nm, "_test_idx_find" if system == "macos" else "test_idx_find")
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
    if set(images) != set(SEEN):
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
