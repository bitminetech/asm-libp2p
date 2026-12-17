#!/usr/bin/env python3
"""Bind the reviewed leaf and both caller arguments to the linked images."""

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
ENTRY = "libp2p_seen_delivered"
VALIDATION = "libp2p_on_validation"
SCORING = "libp2p_on_message_id"
BRANCH = re.compile(r"^(callq?|bl|jal|j|jmpq?|b) (?:ra, )?(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 14, "riscv64": 14, "x86_64": 15}
X86 = (
    "mov rcx, qword ptr [rdi + 0x8]", "mov rdi, qword ptr [rdi]", "test rcx, rcx",
    "je", "movzx eax, word ptr [rsi]", "cmp rax, rdi", "je", "add rsi, 0x2",
    "dec rcx", "jmp", "mov qword ptr [rdx], 0x1", "jmp", "mov qword ptr [rdx], 0x0",
    "xor eax, eax", "ret",
)

# The offsets and bytes pin the stack storage, both absent/present paths in
# validation, the pending-entry test in the message handler, and the result consumers.
CALLS = {
    "x86_64": {
        VALIDATION: (200, 32, 0x1fd, "4881ecc8000000",
            "8b0481 4889442420 31c9 488d742438 4d85e4 740a 418b4c2444 498d742448 "
            "48894c2428 488d7c2420 488d542430", "48837c243000 0f85b1000000"),
        SCORING: (200, 32, 0x254, "4881ecc8000000",
            "4989c4 488b4508 418b4c2444 4889442420 48894c2428 48c744243000000000 49837c243000 7514 488d7c2420 498d742448 488d542430",
            "4c89e1 4c29f9 48894c2438 498b4610 4889442440 4c89ff 488d742420 e866c7ffff"),
    },
    "arm64": {
        VALIDATION: (256, 96, 0x1ac, "a9b07bfd",
            "b8787b29 f90033e9 d280000a 9101e3e1 b4000075 b94046aa 910122a1 f90037ea "
            "910183e0 9101c3e2", "f9403be9 b50003a9"),
        SCORING: (256, 96, 0x234, "a9b07bfd",
            "aa0003f5 f9400689 b94046aa a9062be9 f9003bff f9401aa9 b50000a9 910183e0 910122a1 9101c3e2",
            "cb1b02a9 f9400b8a a907abe9 aa1b03e0 910183e1 97fff2a9"),
    },
    "riscv64": {
        VALIDATION: (272, 112, 0x14c, "716d",
            "0002e283 f896 4301 012c 00098663 0449e303 04898593 fc9a 1888 0110",
            "628a 06029263"),
        SCORING: (272, 112, 0x168, "716d",
            "89aa 00893283 0449e303 f896 fc9a e102 0309b283 00029863 1888 04898593 0110",
            "419982b3 010d3303 e516 e91a 8566 188c e14fd0ef"),
    },
}


WANTS_PARTIAL_ALLOCATIONS = {"x86_64": "4883ec28", "arm64": "a9bc7bfd", "riscv64": "7179"}
WANTS_PARTIAL_VALIDATION_SITE = {"x86_64": 0x3c8, "arm64": 0x308, "riscv64": 0x238}


def caller_edge(runner, target, isa, leaf, length, nm, listing):
    indices = {address: index for index, (address, _, _) in enumerate(listing)}
    expected = {}
    for symbol, (frame, slot, offset, prologue, setup, continuation) in CALLS[isa].items():
        caller = linked_address(runner, target, 1, nm, symbol)
        entry = indices[caller] + (6 if isa == "x86_64" else 0)
        if symbol == VALIDATION:
            wants = linked_address(runner, target, 1, nm, "libp2p_wants_partial")
            if listing[indices[wants]][1] == WANTS_PARTIAL_ALLOCATIONS[isa]:
                offset = WANTS_PARTIAL_VALIDATION_SITE[isa]
        needed = 48 if symbol == VALIDATION else 40
        if listing[entry][1] != prologue or slot % 8 != 0 or slot + needed > frame:
            raise ValueError(f"{runner}: changed local frame of {symbol}")
        expected[caller + offset] = (symbol, frame, slot, offset, setup.split(), continuation.split())

    edges = []
    for index, (address, _, operation) in enumerate(listing):
        if leaf <= address < leaf + length:
            continue
        branch = BRANCH.match(operation)
        if not branch or not leaf <= int(branch[2], 16) < leaf + length:
            continue
        if int(branch[2], 16) != leaf or branch[1] not in CALL_OPS or address not in expected:
            raise ValueError(f"{runner}: unexpected branch into {ENTRY} at {address:#x}")
        symbol, frame, slot, offset, setup, continuation = expected.pop(address)
        before = [row[1] for row in listing[index - len(setup):index]]
        after = [row[1] for row in listing[index + 1:index + 1 + len(continuation)]]
        if before != setup or after != continuation:
            raise ValueError(f"{runner}: changed {symbol} arguments or result consumption")
        edges.append({"caller": symbol, "offset": offset, "frame": frame,
                      "query_offset": slot, "result_offset": slot + 16,
                      "absent_table_offset": slot + 24 if symbol == VALIDATION else None,
                      "present_count_offset": 68, "present_table_offset": 72,
                      "setup": setup, "continuation": continuation})
    if expected:
        raise ValueError(f"{runner}: missing the original calls to {ENTRY}")
    return edges


def normalize_x86(operation):
    if operation.startswith(("je ", "jmp ")):
        return operation.split()[0]
    return operation


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "seen-delivered-test.o":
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
    entry = vector_address(runner, system, nm, "_test_seen_delivered" if system == "macos" else "test_seen_delivered")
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
    if len(decoded) != LENGTHS[isa] or (isa == "x86_64" and tuple(map(normalize_x86, decoded)) != X86):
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
