#!/usr/bin/env python3
"""Bind peer eviction, its checked callee, the peer bind caller and the direct vector runner."""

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
ENTRY = "libp2p_peer_evict"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 29, "x86_64": 29, "riscv64": 32}

# Caller stack allocation, shape slot, first argument instruction, prologue,
# setup through the direct call, then the result reload and miss check.
PATHS = {
    "arm64": {
        "libp2p_peer_bind": (288, 96, 544,
            "a9ae7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb",
            "f942a769 d37df129 f9429f6a a9062be9 910183e0 f942ab61 8b010361 f9429b62 8b020362 9101c3e3",
            'f9403be0 b40021c0',
        ),
    },
    "x86_64": {
        "libp2p_peer_bind": (232, 32, 692,
            "53 55 4154 4155 4156 4157 4881ece8000000",
            "498b8748050000 48c1e003 4889442420 498b8738050000 4889442428 488d7c2420 498bb750050000 4c01fe 498b9730050000 4c01fa 488d4c2430",
            '488b442430 4885c0 0f845a050000',
        ),
    },
    "riscv64": {
        "libp2p_peer_bind": (304, 112, 430,
            "7169 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee",
            "548cb283 028e f896 538cb283 fc96 1888 550cb583 95e6 530cb603 9666 0114",
            '650a 2c050b63',
        ),
    },
}


def lookup_calls(runner, target, isa, nm, listing, positions, symbol):
    frame, first, offset, prologue, header, tail = PATHS[isa][symbol]
    if first % 8 or first + 24 > frame:
        raise ValueError("invalid eviction shape and output slots")
    origin = linked_address(runner, target, 1, nm, symbol)
    at = positions[origin]
    if [row[1] for row in listing[at:at + len(prologue.split())]] != prologue.split():
        raise ValueError(f"{runner}: unexpected frame for {symbol}")
    pc = origin + offset
    at = positions[pc]
    result = []
    previous = None
    for sequence, destination in ((header, ENTRY), (tail, None)):
        words = sequence.split()
        for word in words:
            if tuple(listing[at][:2]) != (pc, word):
                raise ValueError(f"{runner}: {symbol}+{pc-origin:#x} changed instruction")
            pc += len(word) // 2
            at += 1
        if previous is not None:
            previous["result"] = words
        if destination is None:
            break
        address, encoding, operation = listing[at]
        branch = BRANCH.match(operation)
        expected = linked_address(runner, target, 1, nm, destination)
        code = bytes.fromhex(encoding)
        if isa != "x86_64":
            code = code[::-1]
        if (address != pc or not branch or branch[1] not in CALL_OPS
                or len(code) != (5 if isa == "x86_64" else 4)
                or int(branch[2], 16) != expected or call_target(isa, pc, code) != expected):
            raise ValueError(f"{runner}: {symbol}+{pc-origin:#x} must call {destination}")
        previous = dict(caller=symbol, offset=pc-origin, frame=frame, setup=words, target=destination,
                        slots=list(range(first, first+16, 8)), output=first+16)
        result.append(previous)
        at += 1
        pc += len(code)
    return result


def caller_edge(runner, target, isa, leaf, length, nm, listing):
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    expected = {}
    for caller in PATHS[isa]:
        site = lookup_calls(runner, target, isa, nm, listing, positions, caller)[0]
        expected[linked_address(runner, target, 1, nm, caller) + site["offset"]] = site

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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "peer-evict-test.o":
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
    entry = vector_address(runner, system, nm, "_test_peer_evict" if system == "macos" else "test_peer_evict")
    if text_bytes(runner, leaf, len(model), objdump) != model:
        raise ValueError(f"{runner}: vector executable has different {ENTRY} bytes")
    instructions = disassembly(runner, objdump, isa, f"--start-address={entry:#x}",
                               f"--stop-address={entry + 8:#x}")
    branch = BRANCH.match(instructions[0][2]) if instructions and instructions[0][0] == entry else None
    if not branch or branch[1] not in {"b", "j", "jmp", "jmpq"} or int(branch[2], 16) != leaf:
        raise ValueError(f"{runner}: direct test must tail-branch to {ENTRY}")


def check_callee(runner, isa, start, resolve, objdump, model):
    callee = resolve("libp2p_peer_release")
    distance = {"arm64": 208, "x86_64": 192, "riscv64": 176}[isa]
    site = start + {"arm64": 100, "x86_64": 100, "riscv64": 108}[isa]
    encoded = text_bytes(runner, site, 5 if isa == "x86_64" else 4, objdump)
    if callee != start + distance or call_target(isa, site, encoded) != callee:
        raise ValueError(f"{runner}: eviction does not call the bound release implementation")
    if text_bytes(runner, callee, len(model), objdump) != model:
        raise ValueError(f"{runner}: release callee image mismatch")
    return dict(address=callee, call=site, image_sha256=hashlib.sha256(model).hexdigest())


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
    if set(images) != set(PATHS) | {"release-" + key for key in PATHS}:
        raise ValueError("expected wrapper and release images for each ISA")
    image = bytes(images[isa])
    leaf = linked_address(runner, args.target, len(image), args.nm, ENTRY)
    if text_bytes(runner, leaf, len(image), args.objdump) != image:
        raise ValueError(f"{runner}: linked bytes disagree with {ENTRY}'s reviewed image")
    check_vector_entry(args.vectors_runner, system, isa, image, args.nm, args.objdump)
    callee_image = bytes(images["release-" + isa])
    callee = check_callee(runner, isa, leaf,
        lambda name: linked_address(runner, args.target, len(callee_image), args.nm, name),
        args.objdump, callee_image)
    vector = args.vectors_runner
    resolve = lambda name: vector_address(vector, system, args.nm, name)
    vector_callee = check_callee(vector, isa, resolve(ENTRY), resolve, args.objdump, callee_image)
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
        "callee": callee, "vector_callee": vector_callee,
        "calls": caller_edge(runner, args.target, isa, leaf, len(image), args.nm, listing),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
