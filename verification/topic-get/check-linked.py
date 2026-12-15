#!/usr/bin/env python3
"""Check the topic lookup and allocation leaf with its five request adapters."""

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
ENTRY = "libp2p_topic_get"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {'arm64': 58, 'x86_64': 55, 'riscv64': 56}
CALLERS = {
    'arm64': (
        ('libp2p_rpc_sub', 208, 284, 300, 'a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10983ff', 'f104003f 540003e8 910283e3 d2803504 d1002084 f824687f b5ffffc4 f9004be1 910283e2 d2800003 eb01007f 540000a2 38636804 38236844 91000463 17fffffb aa0203e0 910243e1 91002022', 'aa1b03e0 910243e1 9106e022', 'f94127e9 b100053f 540000c0 f942a36a 8b0a036a d280390b 9b0b2920 14000002'),
        ('libp2p_subscribe', 36, 112, 128, 'a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10983ff', 'f104003f 540003e8 910283e3 d2803504 d1002084 f824687f b5ffffc4 f9004be1 910283e2 d2800003 eb01007f 540000a2 38636804 38236844 91000463 17fffffb aa0203e0 910243e1 91002022', 'aa1b03e0 910243e1 9106e022', 'f94127e9 b100053f 540000c0 f942a36a 8b0a036a d280390b 9b0b2920 14000002'),
        ('libp2p_on_publish', 200, 276, 292, 'a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10983ff', 'f104003f 540003e8 910283e3 d2803504 d1002084 f824687f b5ffffc4 f9004be1 910283e2 d2800003 eb01007f 540000a2 38636804 38236844 91000463 17fffffb aa0203e0 910243e1 91002022', 'aa1b03e0 910243e1 9106e022', 'f94127e9 b100053f 540000c0 f942a36a 8b0a036a d280390b 9b0b2920 14000002'),
        ('libp2p_on_topic_params', 44, 120, 136, 'a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10983ff', 'f104003f 540003e8 910283e3 d2803504 d1002084 f824687f b5ffffc4 f9004be1 910283e2 d2800003 eb01007f 540000a2 38636804 38236844 91000463 17fffffb aa0203e0 910243e1 91002022', 'aa1b03e0 910243e1 9106e022', 'f94127e9 b100053f 540000c0 f942a36a 8b0a036a d280390b 9b0b2920 14000002'),
        ('libp2p_on_partial_peers', 52, 128, 144, 'a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10983ff', 'f104003f 540003e8 910283e3 d2803504 d1002084 f824687f b5ffffc4 f9004be1 910283e2 d2800003 eb01007f 540000a2 38636804 38236844 91000463 17fffffb aa0203e0 910243e1 91002022', 'aa1b03e0 910243e1 9106e022', 'f94127e9 b100053f 540000c0 f942a36a 8b0a036a d280390b 9b0b2920 14000002'),
    ),
    'x86_64': (
        ('libp2p_rpc_sub', 211, 282, 302, '53 55 4154 4155 4156 4157 4881ec48020000', '4881fe00010000 7778 488d542460 b9a8010000 31c0 4883e908 4889040a 75f6 4889742450 488d542460 31c9 4839f1 730b 8a040f 88040a 48ffc1 ebf0 4889d7 488d742450 488d5608', '4c89ff 488d742450 488d96b8010000', '488b842408020000 4883f8ff 7413 4869c0c8010000 49038740050000 4c01f8 eb02 31c0'),
        ('libp2p_subscribe', 22, 93, 113, '53 55 4154 4155 4156 4157 4881ec48020000', '4881fe00010000 7778 488d542460 b9a8010000 31c0 4883e908 4889040a 75f6 4889742450 488d542460 31c9 4839f1 730b 8a040f 88040a 48ffc1 ebf0 4889d7 488d742450 488d5608', '4c89ff 488d742450 488d96b8010000', '488b842408020000 4883f8ff 7413 4869c0c8010000 49038740050000 4c01f8 eb02 31c0'),
        ('libp2p_on_publish', 197, 268, 288, '53 55 4154 4155 4156 4157 4881ec48020000', '4881fe00010000 7778 488d542460 b9a8010000 31c0 4883e908 4889040a 75f6 4889742450 488d542460 31c9 4839f1 730b 8a040f 88040a 48ffc1 ebf0 4889d7 488d742450 488d5608', '4c89ff 488d742450 488d96b8010000', '488b842408020000 4883f8ff 7413 4869c0c8010000 49038740050000 4c01f8 eb02 31c0'),
        ('libp2p_on_topic_params', 31, 102, 122, '53 55 4154 4155 4156 4157 4881ec48020000', '4881fe00010000 7778 488d542460 b9a8010000 31c0 4883e908 4889040a 75f6 4889742450 488d542460 31c9 4839f1 730b 8a040f 88040a 48ffc1 ebf0 4889d7 488d742450 488d5608', '4c89ff 488d742450 488d96b8010000', '488b842408020000 4883f8ff 7413 4869c0c8010000 49038740050000 4c01f8 eb02 31c0'),
        ('libp2p_on_partial_peers', 41, 112, 132, '53 55 4154 4155 4156 4157 4881ec48020000', '4881fe00010000 7778 488d542460 b9a8010000 31c0 4883e908 4889040a 75f6 4889742450 488d542460 31c9 4839f1 730b 8a040f 88040a 48ffc1 ebf0 4889d7 488d742450 488d5608', '4c89ff 488d742450 488d96b8010000', '488b842408020000 4883f8ff 7413 4869c0c8010000 49038740050000 4c01f8 eb02 31c0'),
    ),
    'riscv64': (
        ('libp2p_rpc_sub', 144, 210, 222, 'd7010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee', '10000293 06b2e663 0b010293 1a800313 0002b023 02a1 1361 fe031ce3 f12e 1910 4281 00b2fc63 00550333 00034303 005603b3 00638023 0285 b7ed 8532 110c 00858613', '8566 110c 1b858613', '25813283 537d 00628c63 540cb303 9366 1c800393 027282b3 00530533'),
        ('libp2p_subscribe', 32, 98, 110, 'd7010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee', '10000293 06b2e663 0b010293 1a800313 0002b023 02a1 1361 fe031ce3 f12e 1910 4281 00b2fc63 00550333 00034303 005603b3 00638023 0285 b7ed 8532 110c 00858613', '8566 110c 1b858613', '25813283 537d 00628c63 540cb303 9366 1c800393 027282b3 00530533'),
        ('libp2p_on_publish', 142, 208, 220, 'd7010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee', '10000293 06b2e663 0b010293 1a800313 0002b023 02a1 1361 fe031ce3 f12e 1910 4281 00b2fc63 00550333 00034303 005603b3 00638023 0285 b7ed 8532 110c 00858613', '8566 110c 1b858613', '25813283 537d 00628c63 540cb303 9366 1c800393 027282b3 00530533'),
        ('libp2p_on_topic_params', 38, 104, 116, 'd7010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee', '10000293 06b2e663 0b010293 1a800313 0002b023 02a1 1361 fe031ce3 f12e 1910 4281 00b2fc63 00550333 00034303 005603b3 00638023 0285 b7ed 8532 110c 00858613', '8566 110c 1b858613', '25813283 537d 00628c63 540cb303 9366 1c800393 027282b3 00530533'),
        ('libp2p_on_partial_peers', 44, 110, 122, 'd7010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee', '10000293 06b2e663 0b010293 1a800313 0002b023 02a1 1361 fe031ce3 f12e 1910 4281 00b2fc63 00550333 00034303 005603b3 00638023 0285 b7ed 8532 110c 00858613', '8566 110c 1b858613', '25813283 537d 00628c63 540cb303 9366 1c800393 027282b3 00530533'),
    ),
}


def caller_edge(runner, target, isa, leaf, length, nm, listing, objdump):
    locations = {addr: j for j, (addr, _, _) in enumerate(listing)}
    expected = set()
    evidence = []
    digest = linked_address(runner, target, 1, nm, "libp2p_hash")
    for name, begin, hash_off, offset, frame, pre, mid, follow in CALLERS[isa]:
        start = linked_address(runner, target, 1, nm, name)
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
    if len(expected) != 5:
        raise ValueError(f"{runner}: overlapping entry adapters")
    for addr, _, op in listing:
        branch = BRANCH.match(op)
        if branch and not leaf <= addr < leaf+length and leaf <= int(branch[2], 16) < leaf+length:
            if addr not in expected:
                raise ValueError(f"{runner}: unexpected incoming branch at {addr:#x}")
            expected.remove(addr)
    if expected:
        raise ValueError(f"{runner}: missing topic-get call")
    return evidence


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "topic-get-test.o":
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
    entry = vector_address(runner, system, nm, "_test_topic_get" if system == "macos" else "test_topic_get")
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
        raise ValueError("expected a topic-get image for each ISA")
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
