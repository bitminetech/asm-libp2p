#!/usr/bin/env python3
"""Bind the proved QUIC event-room image and the borrow at its production call."""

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
FRAMES = shared["COMPUTED_FRAMES"]
ALLOCATION = {"x86_64": (6, "4883ec48"), "arm64": (0, "a9b87bfd"), "riscv64": (0, 'f7010113')}

ENTRY = "libp2p_qroom"
CALLER = "libp2p_quic_emit"
# Call offset, frame size and result slot, then argument and result instructions.
CALLS = {
    "arm64": (0x128, 128, 96,
              "f942f360 8b000360 910183e1", "f94033e0 f100a01f"),
    "x86_64": (0x15a, 72, 32,
               "498bbfe0050000 4c01ff 488d742420", "488b442420 4883f828"),
    "riscv64": (0x14c, 144, 112,
                "5e0cb503 00ac8533 07010593", "07013503 02800293"),
}
X86 = (
    "xor ecx, ecx", "mov rax, qword ptr [rdi]",
    "sub rax, qword ptr [rdi + 0x8]", "cmovb rax, rcx",
    "sub rax, qword ptr [rdi + 0x10]", "cmovb rax, rcx",
    "mov qword ptr [rsi], rax", "mov rax, rcx", "ret",
)
BRANCH = re.compile(r"^(callq?|bl|jal|j|jmpq?|b) (?:ra, )?(0x[0-9a-f]+)(?:\s|$)")


def caller_edge(runner, target, isa, leaf, length, nm, listing):
    offset, frame, slot, setup, result = CALLS[isa]
    caller = linked_address(runner, target, 1, nm, CALLER)
    sites = {address: index for index, (address, _, _) in enumerate(listing)}
    start = sites[caller]
    allocation, encoding = ALLOCATION[isa]
    prologue = (*FRAMES[isa][:allocation], encoding, *FRAMES[isa][allocation + 1:])
    if isa == "riscv64":
        prologue = tuple("f7010113 00113023 00813423 00913823 01213c23 03313023 03413423 03513823 03613c23 05713023 05813423 05913823 05a13c23 07b13023".split())
    if tuple(row[1] for row in listing[start:start + len(prologue)]) != prologue or slot % 8 or slot + 8 > frame:
        raise ValueError(f"{runner}: {CALLER} does not reserve the registered output word")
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
        edges.append({"caller": CALLER, "offset": offset, "frame": frame,
                      "output_slot": slot, "setup": before, "result": after})
    if len(edges) != 1:
        raise ValueError(f"{runner}: expected one call to {ENTRY}, got {len(edges)}")
    return edges


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "qroom-test.o":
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
    entry = vector_address(runner, system, nm, "_test_qroom" if system == "macos" else "test_qroom")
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
    if len(decoded) != {"x86_64": 9, "arm64": 10, "riscv64": 13}[isa] or (isa == "x86_64" and decoded != X86):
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
