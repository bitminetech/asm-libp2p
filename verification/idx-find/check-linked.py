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

# Frame size, request offset and the complete sequences between the three
# relocated calls, through the caller's return (excluding alignment padding).
PATHS = {
    "arm64": (192, 96,
        "a9b47bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3 aa0103f4 aa1b03e0 910183e1 9101a3e2 9101c3e3 9101e3e4",
        "f100829f 540003a8 f90047f4 910243e0 d2800009 eb14013f 540000a2 38696a6a 3829680a 91000529 17fffffb 910223e1 910203e2",
        "f94043e9 f94037ea 9aca092b 9b0aa569 f90043e9 aa1b03e0 910183e1 9102c3e2",
        "f9405be0 b100041f 540000a0 a9472be9 9b0a2400 8b000360 14000002 d2800000 a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8cc7bfd d65f03c0"),
    "x86_64": (136, 32,
        "53 55 4154 4155 4156 4157 4881ec88000000 4889fb 4889f5 4c89ff 488d742420 488d542428 488d4c2430 4c8d442438",
        "4883fd20 7769 48896c2448 488d7c2450 31c9 4839e9 730b 8a040b 88040f 48ffc1 ebf0 488d742448 488d542440",
        "488b442440 31d2 48f7742428 4889542440 4c89ff 488d742420 488d542470",
        "488b442470 4883f8ff 7410 480faf442438 4803442430 4c01f8 eb02 31c0 4881c488000000 415f 415e 415d 415c 5d 5b c3"),
    "riscv64": (208, 112,
        "7155 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 84aa 892e 8566 188c 18b0 0114 0138",
        "02000293 0522ea63 ed4a 1108 4281 0122fc63 00548333 00034303 005503b3 00638023 0285 b7ed 092c 0910",
        "62ca 7366 0262f2b3 e916 8566 188c 0190",
        "650e 52fd 00550963 62aa 630a 02550533 951a 9566 a011 4501 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6169 8082"),
}


def lookup_calls(runner, target, isa, nm, listing, positions, symbol):
    frame, first, header, staging, reduction, tail = PATHS[isa]
    if first % 8 or first + 88 > frame:
        raise ValueError("invalid lookup request and output slots")
    origin = linked_address(runner, target, 1, nm, symbol)
    at = positions[origin]
    pc = origin
    result = []
    previous = None
    for sequence, destination in (
            (header, symbol.removesuffix("_find") + "_args"),
            (staging, "libp2p_hash"), (reduction, ENTRY), (tail, None)):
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
                        slots=list(range(first, first+32, 8)), output=first+80)
        result.append(previous)
        at += 1
        pc += len(code)
    return result


WRAPPERS = {
    "arm64": (12, 144, "a9be7bfd 910003fd a9010be1",
        "97ffffd9 a9410be1 f9400049 f940082a f9400c2b b100053f 9b0b2929 9a8903e9 f9000049 a8c27bfd d65f03c0"),
    "x86_64": (13, 112, "4883ec18 48893424 4889542408",
        "e87effffff 488b3424 488b542408 488b0a 4c8b4618 4c0fafc1 4c034610 4883f9ff 4c0f44c0 4c8902 4883c418 c3"),
    "riscv64": (8, 112, "1101 e006 e42e e832",
        "f89ff0ef 65a2 6642 00063283 0185b303 02530333 0105b383 931e 0285 005032b3 02530333 00663023 6082 6105 8082"),
}


def caller_edge(runner, target, isa, leaf, length, nm, listing):
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    expected = {}
    caller = "libp2p_seen_find"
    start = linked_address(runner, target, 1, nm, caller)
    offset, distance, before, after = WRAPPERS[isa]
    seq = (before + " " + after).split()
    at = positions[start]
    if (start - leaf != distance or [row[1] for row in listing[at:at + len(seq)]] != seq):
        raise ValueError(f"{runner}: changed seen lookup caller")
    expected[start + offset] = dict(caller=caller, offset=offset, frame=32,
                                    setup=before.split(), result=after.split()[1:], target=ENTRY)
    for caller in ("libp2p_mc_find",):
        site = lookup_calls(runner, target, isa, nm, listing, positions, caller)[2]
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
    if set(images) != set(PATHS):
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
