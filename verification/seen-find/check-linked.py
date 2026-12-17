#!/usr/bin/env python3
"""Bind seen-cache lookup, its checked callee, three callers and the direct vector runner."""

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
ENTRY = "libp2p_seen_find"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 14, "x86_64": 15, "riscv64": 19}

# Caller stack, request slot, offset of argument materialization, frame and
# contiguous instruction runs around the three relocated calls.
PATHS = {
    "arm64": {
        "libp2p_ctl_ihave": (496, 160, 484,
            "a9a17bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb",
            "aa0303e0 aa0403e1 f100803f 54000428 f90067e1 910343e2 d2800009 eb01013f 540000a2 3869680a 3829684a 91000529 17fffffb aa1b03e0 910283e1 9102a3e2 9102c3e3 9102e3e4",
            "910343e0 910323e1 910303e2",
            "f94063e9 f94057ea 9aca092b 9b0aa569 f90063e9 aa1b03e0 910283e1 9103c3e2",
            "f9407be0 b4000080 8b000360 14000002 d2800000",
        ),
        "libp2p_on_publish": (608, 112, 40,
            "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10983ff",
            "91006260 f9400a61 f100803f 54000428 f9004fe1 910283e2 d2800009 eb01013f 540000a2 3869680a 3829684a 91000529 17fffffb aa1b03e0 9101c3e1 9101e3e2 910203e3 910223e4",
            "910283e0 910263e1 910243e2",
            "f9404be9 f9403fea 9aca092b 9b0aa569 f9004be9 aa1b03e0 9101c3e1 910303e2",
            "f94063e0 b4000080 8b000360 14000002 d2800000",
        ),
        "libp2p_on_message_id": (256, 112, 372,
            "a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb",
            "9100e280 f9401a81 f100803f 54000428 f9004fe1 910283e2 d2800009 eb01013f 540000a2 3869680a 3829684a 91000529 17fffffb aa1b03e0 9101c3e1 9101e3e2 910203e3 910223e4",
            "910283e0 910263e1 910243e2",
            "f9404be9 f9403fea 9aca092b 9b0aa569 f9004be9 aa1b03e0 9101c3e1 910303e2",
            "f94063e0 b4000080 8b000360 14000002 d2800000",
        ),
    },
    "x86_64": {
        "libp2p_ctl_ihave": (440, 96, 609,
            "53 55 4154 4155 4156 4157 4881ecb8010000",
            "4889f7 4889c6 4883fe20 0f8799000000 4889b42488000000 488d942490000000 31c9 4839f1 730b 8a040f 88040a 48ffc1 ebf0 4c89ff 488d742460 488d542468 488d4c2470 4c8d442478",
            "488dbc2490000000 488db42488000000 488d942480000000",
            "488b842480000000 31d2 48f7742468 4889942480000000 4c89ff 488d742460 488d9424b0000000",
            "488b8424b0000000 4885c0 7407 4c01f8 eb02 31c0",
        ),
        "libp2p_on_publish": (584, 48, 28,
            "53 55 4154 4155 4156 4157 4881ec48020000",
            "488d7b18 488b7310 4883fe20 0f8784000000 4889742458 488d542460 31c9 4839f1 730b 8a040f 88040a 48ffc1 ebf0 4c89ff 488d742430 488d542438 488d4c2440 4c8d442448",
            "488d7c2460 488d742458 488d542450",
            "488b442450 31d2 48f7742438 4889542450 4c89ff 488d742430 488d942480000000",
            "488b842480000000 4885c0 7407 4c01f8 eb02 31c0",
        ),
        "libp2p_on_message_id": (200, 48, 381,
            "53 55 4154 4155 4156 4157 4881ecc8000000",
            "488d7d38 488b7530 4883fe20 0f8784000000 4889742458 488d542460 31c9 4839f1 730b 8a040f 88040a 48ffc1 ebf0 4c89ff 488d742430 488d542438 488d4c2440 4c8d442448",
            "488d7c2460 488d742458 488d542450",
            "488b442450 31d2 48f7742438 4889542450 4c89ff 488d742430 488d942480000000",
            "488b842480000000 4885c0 7407 4c01f8 eb02 31c0",
        ),
    },
    "riscv64": {
        "libp2p_ctl_ihave": (512, 176, 364,
            "7101 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee",
            "8536 85ba 02000293 04b2eb63 edae 1190 4281 00b2fc63 00550333 00034303 005603b3 00638023 0285 b7ed 8566 190c 1930 0194 01b8",
            "1188 09ac 0990",
            "62ce 736a 0262f2b3 e996 8566 190c 0210",
            "6512 c501 9566 a011 4501",
        ),
        "libp2p_on_publish": (656, 128, 34,
            "d7010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee",
            "01848513 688c 02000293 04b2eb63 f52e 1910 4281 00b2fc63 00550333 00034303 005603b3 00638023 0285 b7ed 8566 010c 0130 0914 0938",
            "1908 112c 1110",
            "728a 632a 0262f2b3 f116 8566 010c 0990",
            "654e c501 9566 a011 4501",
        ),
        "libp2p_on_message_id": (272, 128, 226,
            "716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee",
            "03890513 03093583 02000293 04b2eb63 f52e 1910 4281 00b2fc63 00550333 00034303 005603b3 00638023 0285 b7ed 8566 010c 0130 0914 0938",
            "1908 112c 1110",
            "728a 632a 0262f2b3 f116 8566 010c 0990",
            "654e c501 9566 a011 4501",
        ),
    },
}



def lookup_calls(runner, target, isa, nm, listing, positions, symbol):
    frame, first, offset, prologue, header, staging, reduction, tail = PATHS[isa][symbol]
    if first % 8 or first + 88 > frame:
        raise ValueError("invalid lookup request and output slots")
    origin = linked_address(runner, target, 1, nm, symbol)
    at = positions[origin]
    if [row[1] for row in listing[at:at + len(prologue.split())]] != prologue.split():
        raise ValueError(f"{runner}: unexpected frame for {symbol}")
    pc = origin + offset
    at = positions[pc]
    result = []
    previous = None
    for sequence, destination in (
            (header, "libp2p_seen_args"),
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


def caller_edge(runner, target, isa, leaf, length, nm, listing):
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    expected = {}
    for caller in PATHS[isa]:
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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "seen-find-test.o":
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
    entry = vector_address(runner, system, nm, "_test_seen_find" if system == "macos" else "test_seen_find")
    if text_bytes(runner, leaf, len(model), objdump) != model:
        raise ValueError(f"{runner}: vector executable has different {ENTRY} bytes")
    instructions = disassembly(runner, objdump, isa, f"--start-address={entry:#x}",
                               f"--stop-address={entry + 8:#x}")
    branch = BRANCH.match(instructions[0][2]) if instructions and instructions[0][0] == entry else None
    if not branch or branch[1] not in {"b", "j", "jmp", "jmpq"} or int(branch[2], 16) != leaf:
        raise ValueError(f"{runner}: direct test must tail-branch to {ENTRY}")


def check_callee(runner, isa, start, resolve, objdump, model):
    callee = resolve("libp2p_idx_find")
    distance = 144 if isa == "arm64" else 112
    site = start + {"arm64": 12, "x86_64": 13, "riscv64": 8}[isa]
    encoded = text_bytes(runner, site, 5 if isa == "x86_64" else 4, objdump)
    if callee != start - distance or call_target(isa, site, encoded) != callee:
        raise ValueError(f"{runner}: lookup does not call the bound index implementation")
    if text_bytes(runner, callee, len(model), objdump) != model:
        raise ValueError(f"{runner}: index callee image mismatch")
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
    if set(images) != set(PATHS) | {"idx-" + key for key in PATHS}:
        raise ValueError("expected wrapper and index images for each ISA")
    image = bytes(images[isa])
    leaf = linked_address(runner, args.target, len(image), args.nm, ENTRY)
    if text_bytes(runner, leaf, len(image), args.objdump) != image:
        raise ValueError(f"{runner}: linked bytes disagree with {ENTRY}'s reviewed image")
    check_vector_entry(args.vectors_runner, system, isa, image, args.nm, args.objdump)
    callee_image = bytes(images["idx-" + isa])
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
