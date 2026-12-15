#!/usr/bin/env python3
"""Bind slot allocation, its five calls and the direct vector runner."""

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
ENTRY = "libp2p_alloc_slot"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 27, "x86_64": 28, "riscv64": 25}

# Each row pins the caller frame, call offset, argument setup and continuation.
CALLS = {
    "arm64": (
        ("libp2p_conn_new", "a9b87bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 64,
         "f9428b69 f9428f6a a9062be9 d280d209 f9003be9 910183e0 aa1b03e1 9101e3e2",
         "f9403fe0 b4000040 8b000360"),
        ("libp2p_stream_new", "a9b87bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 88,
         "f9429369 f942976a a9062be9 d2802e09 f9003be9 910183e0 aa1b03e1 9101e3e2",
         "f9403fe0 b4000040 8b000360"),
        ("libp2p_rpc_msg", "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10a03ff", 392,
         "f942cb69 f942cf6a a9062be9 d2800c09 f9003be9 910183e0 aa1b03e1 9101e3e2",
         "f9403fe0 b4000040 8b000360"),
        ("libp2p_peer_bind", "a9ae7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 472,
         "f9429b69 f9429f6a a9062be9 d2801709 f9003be9 910183e0 aa1b03e1 9101e3e2",
         "f9403fe0 b4000040 8b000360"),
        ("libp2p_peer_bind", "a9ae7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 580,
         "f9429b69 f9429f6a a9062be9 d2801709 f9003be9 910183e0 aa1b03e1 9101e3e2",
         "f9403fe0 b4000040 8b000360"),
    ),
    "x86_64": (
        ("libp2p_conn_new", "53 55 4154 4155 4156 4157 4883ec48", 63,
         "498b8710050000 4889442420 498b8718050000 4889442428 48c744243090060000 488d7c2420 4c89fe 488d542438",
         "488b442438 4885c0 7403 4c01f8"),
        ("libp2p_stream_new", "53 55 4154 4155 4156 4157 4883ec48", 88,
         "498b8720050000 4889442420 498b8728050000 4889442428 48c744243070010000 488d7c2420 4c89fe 488d542438",
         "488b442438 4885c0 7403 4c01f8"),
        ("libp2p_rpc_msg", "53 55 4154 4155 4156 4157 4881ec48020000", 431,
         "498b8790050000 4889442420 498b8798050000 4889442428 48c744243060000000 488d7c2420 4c89fe 488d542438",
         "488b442438 4885c0 7403 4c01f8"),
        ("libp2p_peer_bind", "53 55 4154 4155 4156 4157 4881ece8000000", 604,
         "498b8730050000 4889442420 498b8738050000 4889442428 48c7442430b8000000 488d7c2420 4c89fe 488d542438",
         "488b442438 4885c0 7403 4c01f8"),
        ("libp2p_peer_bind", "53 55 4154 4155 4156 4157 4881ece8000000", 757,
         "498b8730050000 4889442420 498b8738050000 4889442428 48c7442430b8000000 488d7c2420 4c89fe 488d542438",
         "488b442438 4885c0 7403 4c01f8"),
    ),
    "riscv64": (
        ("libp2p_conn_new", "7175 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 54,
         "510cb283 f896 518cb283 fc96 69000293 e116 1888 85e6 0130",
         "652a c111 9566"),
        ("libp2p_stream_new", "7175 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 72,
         "520cb283 f896 528cb283 fc96 17000293 e116 1888 85e6 0130",
         "652a c111 9566"),
        ("libp2p_rpc_msg", "d7010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 292,
         "590cb283 f896 598cb283 fc96 06000293 e116 1888 85e6 0130",
         "652a c111 9566"),
        ("libp2p_peer_bind", "7169 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 374,
         "530cb283 f896 538cb283 fc96 0b800293 e116 1888 85e6 0130",
         "652a c111 9566"),
        ("libp2p_peer_bind", "7169 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 454,
         "530cb283 f896 538cb283 fc96 0b800293 e116 1888 85e6 0130",
         "652a c111 9566"),
    ),
}


def caller_edge(runner, target, isa, leaf, length, nm, listing):
    indices = {address: index for index, (address, _, _) in enumerate(listing)}
    expected = {}
    for symbol, frame, offset, setup, after in CALLS[isa]:
        caller = linked_address(runner, target, 1, nm, symbol)
        prefix, args, suffix = frame.split(), setup.split(), after.split()
        start, site = indices[caller], indices[caller + offset]
        expected[caller + offset] = (symbol, offset, setup, after)
        if ([raw for _, raw, _ in listing[start:start + len(prefix)]] != prefix
                or [raw for _, raw, _ in listing[site - len(args):site]] != args
                or [raw for _, raw, _ in listing[site + 1:site + 1 + len(suffix)]] != suffix):
            raise ValueError(f"{runner}: changed slot request or continuation in {symbol}")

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
        symbol, offset, setup, after = expected.pop(address)
        edges.append({"caller": symbol, "offset": offset,
                      "setup": setup, "result": after})
    if expected:
        raise ValueError(f"{runner}: missing the original calls to {ENTRY}")
    return edges


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "alloc-slot-test.o":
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
    entry = vector_address(runner, system, nm, "_test_alloc_slot" if system == "macos" else "test_alloc_slot")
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
