#!/usr/bin/env python3
"""Bind the reviewed leaf and all three incoming calls to the linked images."""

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
ENTRY = "libp2p_pend_status"
BRANCH = re.compile(r"^(callq?|bl|jal|j|jmpq?|b) (?:ra, )?(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 22, "x86_64": 22, "riscv64": 21}

# Bind the validated event handle or the timer's Handle result, the kind,
# each message status and both pointers at all three production calls.
CALLS = {
    "arm64": (
        ("libp2p_on_message_id", 256, 96, 620, "a9b07bfd",
         "f9400a60 d2800229 a90603e9 d2800049 f9003be9 f9400780 910183e1", "cb1b028a"),
        ("libp2p_on_message_id", 256, 96, 992, "a9b07bfd",
         "f9400a60 d2800229 a90603e9 d2800029 f9003be9 f9400780 910183e1", "a94573fb"),
        ("libp2p_gossip_timers", 128, 96, 176, "a9b87bfd",
         "f9403fe0 d2800229 a90603e9 d2800069 f9003be9 f9400780 910183e1", "cb1b026a"),
    ),
    "x86_64": (
        ("libp2p_on_message_id", 200, 32, 670, "4881ecc8000000",
         "488b4310 48c744242011000000 4889442428 48c744243002000000 498b7e08 488d742420", "4889e9"),
        ("libp2p_on_message_id", 200, 32, 1134, "4881ecc8000000",
         "488b4310 48c744242011000000 4889442428 48c744243001000000 498b7e08 488d742420", "4881c4c8000000"),
        ("libp2p_gossip_timers", 72, 32, 200, "4883ec48",
         "488b442438 48c744242011000000 4889442428 48c744243003000000 498b7e08 488d742420", "4889d9"),
    ),
    "riscv64": (
        ("libp2p_on_message_id", 272, 112, 402, "716d",
         "6888 42c5 f896 fcaa 4289 e116 008d3503 188c", "41990333"),
        ("libp2p_on_message_id", 272, 112, 716, "716d",
         "6888 42c5 f896 fcaa 4285 e116 008d3503 188c", "6082"),
        ("libp2p_gossip_timers", 144, 112, 146, "7175",
         "652a 42c5 f896 fcaa 428d e116 008d3503 188c", "41948333"),
    ),
}


def caller_edge(runner, target, isa, leaf, length, nm, listing):
    indices = {address: index for index, (address, _, _) in enumerate(listing)}
    expected = {}
    for symbol, frame, slot, offset, prologue, setup, continuation in CALLS[isa]:
        caller = linked_address(runner, target, 1, nm, symbol)
        entry = indices[caller] + (6 if isa == "x86_64" else 0)
        needed = 24
        if listing[entry][1] != prologue or slot % 8 != 0 or slot + needed > frame:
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
            raise ValueError(f"{runner}: changed {symbol} arguments or result consumption")
        edges.append({"caller": symbol, "offset": offset, "frame": frame,
                      "request_offset": slot,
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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "pend-status-test.o":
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
    entry = vector_address(runner, system, nm, "_test_pend_status" if system == "macos" else "test_pend_status")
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
