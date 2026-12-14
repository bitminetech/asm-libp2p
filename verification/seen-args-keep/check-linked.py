#!/usr/bin/env python3
"""Bind the proved seen-index image and the borrow at its production call."""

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
FRAMES = {
    "x86_64": ("53", "55", "4154", "4155", "4156", "4157", "4881ecc8000000"),
    "arm64": ("a9b07bfd", "910003fd", "a90153f3", "a9025bf5", "a90363f7", "a9046bf9", "a90573fb"),
    "riscv64": ("716d", "e006", "e422", "e826", "ec4a", "f04e", "f452", "f856",
                "fc5a", "e0de", "e4e2", "e8e6", "ecea", "f0ee"),
}

ENTRY = "libp2p_seen_args_keep"
CALLER = "libp2p_seen_add"
# The caller loads the hash result before the spill and argument setup. It then
# reconstitutes the index pointer and passes the four live values.
CALLS = {
    "arm64": (0x1a8, 256, 96, "f9403be0 f9003be0 91158360 910183e1",
              "f94033e0 8b000360 f94037e1 aa1703e2 f9403be3"),
    "x86_64": (0x1d0, 200, 40, "488b442438 4889442438 498dbf60050000 488d742428",
               "488b7c2428 4c01ff 488b742430 488b1424 488b4c2438"),
    "riscv64": (0x112, 272, 112, "650a e12a 560c8513 188c",
                "7546 9566 75e6 8656 668a"),
}
X86 = (
    "mov rax, qword ptr [rdi + 0x8]", "mov r8, qword ptr [rdi]",
    "add r8, r8", "mov qword ptr [rsi], rax", "mov qword ptr [rsi + 0x8], r8",
    "xor eax, eax", "ret",
)
BRANCH = re.compile(r"^(callq?|bl|jal|j|jmpq?|b) (?:ra, )?(0x[0-9a-f]+)(?:\s|$)")


def caller_edge(runner, target, isa, leaf, length, nm, listing):
    offset, frame, slot, setup, result = CALLS[isa]
    caller = linked_address(runner, target, 1, nm, CALLER)
    sites = {address: index for index, (address, _, _) in enumerate(listing)}
    start = sites[caller]
    prologue = FRAMES[isa]
    if tuple(row[1] for row in listing[start:start + len(prologue)]) != prologue or slot % 8 or slot + 24 > frame:
        raise ValueError(f"{runner}: {CALLER} does not reserve the registered result and hash spill")
    hash_entry = linked_address(runner, target, 1, nm, "libp2p_hash")
    insert_entry = linked_address(runner, target, 1, nm, "libp2p_idx_add")

    def is_call(operation, destination):
        branch = BRANCH.match(operation)
        return branch and branch[1] in {"call", "callq", "bl", "jal"} and int(branch[2], 16) == destination

    edges = []
    for index, (address, _, operation) in enumerate(listing):
        branch = BRANCH.match(operation)
        if not branch:
            continue
        destination = int(branch[2], 16)
        if not leaf <= destination < leaf + length:
            continue
        if (destination != leaf or address != caller + offset or
                branch[1] not in {"call", "callq", "bl", "jal"}):
            raise ValueError(f"{runner}: unexpected branch into {ENTRY} at {address:#x}")
        before = setup.split()
        after = result.split()
        if ([row[1] for row in listing[index - len(before):index]] != before or
                [row[1] for row in listing[index + 1:index + 1 + len(after)]] != after):
            raise ValueError(f"{runner}: changed {CALLER} arguments or result loads")
        if not (is_call(listing[index - len(before) - 1][2], hash_entry) and
                is_call(listing[index + len(after) + 1][2], insert_entry)):
            raise ValueError(f"{runner}: expected linked hash source and index-insertion consumer")
        edges.append({"caller": CALLER, "offset": offset, "frame": frame,
                      "output_slot": slot, "hash_slot": slot + 16,
                      "setup": before, "result": after,
                      "hash_callee": "libp2p_hash", "index_callee": "libp2p_idx_add"})
    if len(edges) != 1:
        raise ValueError(f"{runner}: expected one call to {ENTRY}, got {len(edges)}")
    return edges


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "seen-args-keep-test.o":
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
    entry = vector_address(runner, system, nm, "_test_seen_args_keep" if system == "macos" else "test_seen_args_keep")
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
    if len(decoded) != 7 or (isa == "x86_64" and decoded != X86):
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
