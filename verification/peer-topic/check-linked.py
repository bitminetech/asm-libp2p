#!/usr/bin/env python3
"""Check the peer topic action and subscription adapters."""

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
ENTRY = "libp2p_peer_topic"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {'arm64': 36, 'x86_64': 37, 'riscv64': 36}
CALLERS = {
    'arm64': (
        ('libp2p_rpc_sub', 576, 'a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10983ff', 'aa1303e0 aa1903e1 d2800022 f9429b69 8b090369 d280170a 9b0a2409 b9400129 aa098009 a9060be9 f9400780 910183e2', '1400005a'),
        ('libp2p_rpc_sub', 928, 'a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10983ff', 'aa1303e0 aa1903e1 d2800002 f9429b69 8b090369 d280170a 9b0a2409 b9400129 aa098009 a9060be9 f9400780 910183e2', 'aa1903e0'),
    ),
    'x86_64': (
        ('libp2p_rpc_sub', 696, '53 55 4154 4155 4156 4157 4881ec78020000', '4889df 4889c6 ba01000000 4869c7b8000000 49038730050000 418b0407 48c1e020 4809f8 4889442420 4889542428 498b7e08 488d542420', 'e982010000'),
        ('libp2p_rpc_sub', 1077, '53 55 4154 4155 4156 4157 4881ec78020000', '4889df 4889c6 31d2 4869c7b8000000 49038730050000 418b0407 48c1e020 4809f8 4889442420 4889542428 498b7e08 488d542420', '488b7c2410'),
    ),
    'riscv64': (
        ('libp2p_rpc_sub', 456, 'd4010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee', '8526 85de 4605 530cb283 92e6 0b800313 02a30333 929a 0002e283 1282 00a2e2b3 f896 fcb2 008d3503 1890', 'aa01'),
        ('libp2p_rpc_sub', 722, 'd4010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee', '8526 85de 4601 530cb283 92e6 0b800313 02a30333 929a 0002e283 1282 00a2e2b3 f896 fcb2 008d3503 1890', '855e'),
    ),
}


def caller_edge(runner, target, isa, leaf, length, nm, listing, objdump):
    locations = {addr: j for j, (addr, _, _) in enumerate(listing)}
    expected = set()
    evidence = []
    for name, offset, frame, request, follow in CALLERS[isa]:
        setup = request.split()
        start = linked_address(runner, target, 1, nm, name)
        first = locations[start]
        pos = locations[start + offset]
        addr, raw, decoded = listing[pos]
        if [r[1] for r in listing[first:first+len(frame.split())]] != frame.split():
            raise ValueError(f"{runner}: changed scratch frame at {name}")
        if [r[1] for r in listing[pos-len(setup):pos]] != setup or listing[pos+1][1] != follow:
            raise ValueError(f"{runner}: changed request or continuation at {name}+{offset}")
        enc = bytes.fromhex(raw)
        branch = BRANCH.match(decoded)
        if not branch or branch[1] not in CALL_OPS or int(branch[2], 16) != leaf or call_target(
                isa, addr, enc if isa == "x86_64" else enc[::-1]) != leaf:
            raise ValueError(f"{runner}: mismatched call in {name}")
        expected.add(addr)
        evidence.append(dict(caller=name, offset=offset, resume=offset+len(enc)))
    if len(expected) != 2:
        raise ValueError(f"{runner}: overlapping entry adapters")
    for addr, _, op in listing:
        branch = BRANCH.match(op)
        if branch and not leaf <= addr < leaf+length and leaf <= int(branch[2], 16) < leaf+length:
            if addr not in expected:
                raise ValueError(f"{runner}: unexpected incoming branch at {addr:#x}")
            expected.remove(addr)
    if expected:
        raise ValueError(f"{runner}: missing peer-topic call")
    return evidence


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "peer-topic-test.o":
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
    entry = vector_address(runner, system, nm, "_test_peer_topic" if system == "macos" else "test_peer_topic")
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
    if set(images) != set(LENGTHS):
        raise ValueError("expected a peer-topic image for each ISA")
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
        "calls": caller_edge(runner, args.target, isa, leaf, len(image), args.nm, listing, args.objdump),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
