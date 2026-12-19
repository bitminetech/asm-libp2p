#!/usr/bin/env python3
"""Check the topic parameter update and the event dispatcher packing path."""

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
ENTRY = "libp2p_on_topic_params"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {'arm64': 65, 'x86_64': 61, 'riscv64': 64}
GUARDS = {
    'arm64': (452, 'f1004d3f 540003c0 f100513f 54000061'),
    'x86_64': (376, '4883f813 7507 90 90 90 eb53 eb4c'),
    'riscv64': (344, '434d 00659563 0001 a095 a091'),
}
CALLERS = {
    'arm64': (
        ('libp2p_event', 576, 692, 708, 'a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb f9400409', 'f9400801 f104003f 54fffee8 91070385 f90000a1 d2800203 f82368bf 91002063 f104c07f 54ffffa1 91006006 9104c0a7 d2800003 f86368c4 f82368e4 91002063 f102207f 54ffff81 91028006 910040a0 d2800003 eb01007f 540000a2 386368c4 38236804 91000463 17fffffb aa0503e1 910020a2', 'aa1b03e0 91070381 9106e022', '17ffffd7'),
    ),
    'x86_64': (
        ('libp2p_event', 470, 580, 602, '4883ec08 488b4708', '488b7710 4881fe00010000 77ee 4d8d86c0010000 498930 b910000000 31c0 49890408 4883c108 4881f930010000 75ef 31c9 488b440f18 4989840830010000 4883c108 4881f988000000 75e6 31c9 4839f1 7311 8a840fa0000000 4188440810 48ffc1 ebea 498d7810 4c89c6 498d5008', '4c89ff 498db6c0010000 488d96b8010000', 'e96dffffff'),
    ),
    'riscv64': (
        ('libp2p_event', 452, 546, 560, '7159 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 650c', '690c 10000293 fcb2eee3 1c0d0793 e38c 01078293 13078313 0002b023 02a1 fe629de3 01850293 0a050393 0002be03 01c33023 02a1 0321 fe729ae3 01078513 4281 00b2fc63 00538333 00034e03 00550333 01c30023 0285 b7ed 85be 00878613', '8566 1c0d0593 1b858613', 'bf8d'),
    ),
}


def caller_edge(runner, target, isa, leaf, length, nm, listing, objdump):
    locations = {addr: j for j, (addr, _, _) in enumerate(listing)}
    expected = set()
    evidence = []
    digest = linked_address(runner, target, 1, nm, "libp2p_hash")
    for name, begin, hash_off, offset, frame, pre, mid, follow in CALLERS[isa]:
        start = linked_address(runner, target, 1, nm, name)
        off, guard = GUARDS[isa]
        test = locations[start+off]
        if [r[1] for r in listing[test:test+len(guard.split())]] != guard.split():
            raise ValueError(f"{runner}: changed event dispatch for topic parameters")
        first, prep = locations[start], locations[start + begin]
        hashed, pos = locations[start + hash_off], locations[start + offset]
        if [r[1] for r in listing[first:first+len(frame.split())]] != frame.split():
            raise ValueError(f"{runner}: changed scratch frame at {name}")
        for chunk, pin in ((listing[prep:hashed], pre), (listing[hashed+1:pos], mid),
                           (listing[pos+1:pos+1+len(follow.split())], follow)):
            if [r[1] for r in chunk] != pin.split():
                raise ValueError(f"{runner}: changed request or continuation at {name}+{offset}")
        for site, dest in ((hashed, digest), (pos, leaf)):
            addr, raw, decoded = listing[site]
            enc = bytes.fromhex(raw)
            branch = BRANCH.match(decoded)
            if not branch or branch[1] not in CALL_OPS or int(branch[2], 16) != dest or call_target(
                    isa, addr, enc if isa == "x86_64" else enc[::-1]) != dest:
                raise ValueError(f"{runner}: mismatched call in {name}")
        expected.add(addr)
        evidence.append(dict(caller=name, offset=offset, hash_offset=hash_off, resume=offset+len(enc)))
    if len(expected) != 1:
        raise ValueError(f"{runner}: overlapping entry adapters")
    for addr, _, op in listing:
        branch = BRANCH.match(op)
        if branch and not leaf <= addr < leaf+length and leaf <= int(branch[2], 16) < leaf+length:
            if addr not in expected:
                raise ValueError(f"{runner}: unexpected incoming branch at {addr:#x}")
            expected.remove(addr)
    if expected:
        raise ValueError(f"{runner}: missing on-topic-params call")
    return evidence


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "on-topic-params-test.o":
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
    entry = vector_address(runner, system, nm, "_test_on_topic_params" if system == "macos" else "test_on_topic_params")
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
        raise ValueError("expected a on-topic-params image for each ISA")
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
