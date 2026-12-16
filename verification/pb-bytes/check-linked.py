#!/usr/bin/env python3
"""Check the protobuf byte writer and its 22 incoming adapters."""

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
ENTRY = "libp2p_pb_bytes"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 39, "x86_64": 40, "riscv64": 38}
CALLERS = {
    "arm64": (
        ("libp2p_sign_static", "a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10303ff", (
            ((696, 768), "f900a7e0 f90093e1 f90097e3 92400844 f9009be4 92400804 f9009fe4 927df041 927df002 910483e0 91008003 libp2p_pb_bytes f940a7e0 f940a3e1 8b010000"),
        )),
        ("libp2p_gs_send_sub", "a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            ((188,), "f90047e0 f90033e1 f90037e3 92400844 f9003be4 92400804 f9003fe4 927df041 927df002 910183e0 91008003 libp2p_pb_bytes f94047e0 f94043e1 8b010000"),
        )),
        ("libp2p_gs_send_msg", "a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            ((212, 284), "f90047e0 f90033e1 f90037e3 92400844 f9003be4 92400804 f9003fe4 927df041 927df002 910183e0 91008003 libp2p_pb_bytes f94047e0 f94043e1 8b010000"),
        )),
        ("libp2p_gs_send_graft", "a9b37bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            ((284,), "f90047e0 f90033e1 f90037e3 92400844 f9003be4 92400804 f9003fe4 927df041 927df002 910183e0 91008003 libp2p_pb_bytes f94047e0 f94043e1 8b010000"),
        )),
        ("libp2p_gs_send_prune", "a9b27bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            ((320,), "f90047e0 f90033e1 f90037e3 92400844 f9003be4 92400804 f9003fe4 927df041 927df002 910183e0 91008003 libp2p_pb_bytes f94047e0 f94043e1 8b010000"),
        )),
        ("libp2p_gs_send_ids", "a9b37bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            ((416, 516), "f9004fe0 f9003be1 f9003fe3 92400844 f90043e4 92400804 f90047e4 927df041 927df002 9101c3e0 91008003 libp2p_pb_bytes f9404fe0 f9404be1 8b010000"),
        )),
        ("libp2p_gs_send_partial", "a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            ((388, 460, 548, 624), "f90047e0 f90033e1 f90037e3 92400844 f9003be4 92400804 f9003fe4 927df041 927df002 910183e0 91008003 libp2p_pb_bytes f94047e0 f94043e1 8b010000"),
        )),
        ("libp2p_identify", "a9b27bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10143ff", (
            ((560, 632, 704, 784, 864, 936, 1024, 1112, 1188), "f9006fe0 f9005be1 f9005fe3 92400844 f90063e4 92400804 f90067e4 927df041 927df002 9102c3e0 91008003 libp2p_pb_bytes f9406fe0 f9406be1 8b010000"),
        )),
    ),
    "x86_64": (
        ("libp2p_sign_static", "53 55 4154 4155 4156 4157 4881ec88010000", (
            ((898, 1019), "4889bc2408010000 4889b424e0000000 48898c24e8000000 4889d6 4883e207 48899424f0000000 4889fa 4883e707 4889bc24f8000000 4883e6f8 4883e2f8 488dbc24e0000000 488d8c2400010000 libp2p_pb_bytes 488b842408010000 4803842400010000"),
        )),
        ("libp2p_gs_send_sub", "53 55 4154 4155 4156 4157 4883ec58", (
            ((187,), "48897c2448 4889742420 48894c2428 4889d6 4883e207 4889542430 4889fa 4883e707 48897c2438 4883e6f8 4883e2f8 488d7c2420 488d4c2440 libp2p_pb_bytes 488b442448 4803442440"),
        )),
        ("libp2p_gs_send_msg", "53 55 4154 4155 4156 4157 4883ec58", (
            ((217, 305), "48897c2448 4889742420 48894c2428 4889d6 4883e207 4889542430 4889fa 4883e707 48897c2438 4883e6f8 4883e2f8 488d7c2420 488d4c2440 libp2p_pb_bytes 488b442448 4803442440"),
        )),
        ("libp2p_gs_send_graft", "53 55 4154 4155 4156 4157 4881ec98000000", (
            ((314,), "48897c2448 4889742420 48894c2428 4889d6 4883e207 4889542430 4889fa 4883e707 48897c2438 4883e6f8 4883e2f8 488d7c2420 488d4c2440 libp2p_pb_bytes 488b442448 4803442440"),
        )),
        ("libp2p_gs_send_prune", "53 55 4154 4155 4156 4157 4881eca8000000", (
            ((377,), "48897c2448 4889742420 48894c2428 4889d6 4883e207 4889542430 4889fa 4883e707 48897c2438 4883e6f8 4883e2f8 488d7c2420 488d4c2440 libp2p_pb_bytes 488b442448 4803442440"),
        )),
        ("libp2p_gs_send_ids", "53 55 4154 4155 4156 4157 4881ec88000000", (
            ((453, 586), "48897c2458 4889742430 48894c2438 4889d6 4883e207 4889542440 4889fa 4883e707 48897c2448 4883e6f8 4883e2f8 488d7c2430 488d4c2450 libp2p_pb_bytes 488b442458 4803442450"),
        )),
        ("libp2p_gs_send_partial", "53 55 4154 4155 4156 4157 4883ec58", (
            ((430, 519, 625, 719), "48897c2448 4889742420 48894c2428 4889d6 4883e207 4889542430 4889fa 4883e707 48897c2438 4883e6f8 4883e2f8 488d7c2420 488d4c2440 libp2p_pb_bytes 488b442448 4803442440"),
        )),
        ("libp2p_identify", "53 55 4154 4155 4156 4157 4881ecd8000000", (
            ((791, 897, 1007, 1127, 1247, 1357, 1511, 1652, 1774), "4889bc2498000000 4889742470 48894c2478 4889d6 4883e207 4889942480000000 4889fa 4883e707 4889bc2488000000 4883e6f8 4883e2f8 488d7c2470 488d8c2490000000 libp2p_pb_bytes 488b842498000000 4803842490000000"),
        )),
    ),
    "riscv64": (
        ("libp2p_sign_static", "7145 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            ((454, 506), "eeaa fa2e fe36 00767713 e2ba 00757713 e6ba ff867593 ff857613 1a08 02050693 libp2p_pb_bytes 6576 65d6 952e"),
        )),
        ("libp2p_gs_send_sub", "7135 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            ((148,), "ed2a f8ae fcb6 00767713 e13a 00757713 e53a ff867593 ff857613 1888 02050693 libp2p_pb_bytes 656a 65ca 952e"),
        )),
        ("libp2p_gs_send_msg", "7135 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            ((140, 192), "ed2a f8ae fcb6 00767713 e13a 00757713 e53a ff867593 ff857613 1888 02050693 libp2p_pb_bytes 656a 65ca 952e"),
        )),
        ("libp2p_gs_send_graft", "7115 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            ((200,), "ed2a f8ae fcb6 00767713 e13a 00757713 e53a ff867593 ff857613 1888 02050693 libp2p_pb_bytes 656a 65ca 952e"),
        )),
        ("libp2p_gs_send_prune", "7151 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            ((220,), "ed2a f8ae fcb6 00767713 e13a 00757713 e53a ff867593 ff857613 1888 02050693 libp2p_pb_bytes 656a 65ca 952e"),
        )),
        ("libp2p_gs_send_ids", "7115 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            ((286, 358), "f52a e12e e536 00767713 e93a 00757713 ed3a ff867593 ff857613 0108 02050693 libp2p_pb_bytes 752a 758a 952e"),
        )),
        ("libp2p_gs_send_partial", "7135 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            ((274, 324, 390, 442), "ed2a f8ae fcb6 00767713 e13a 00757713 e53a ff867593 ff857613 1888 02050693 libp2p_pb_bytes 656a 65ca 952e"),
        )),
        ("libp2p_identify", "7129 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            ((388, 436, 490, 552, 614, 668, 734, 796, 850), "f5aa e1ae e5b6 00767713 e9ba 00757713 edba ff867593 ff857613 0188 02050693 libp2p_pb_bytes 752e 758e 952e"),
        )),
    ),
}


def caller_edge(runner, target, isa, leaf, length, nm, listing, objdump):
    locations = {addr: j for j, (addr, _, _) in enumerate(listing)}
    expected = set()
    evidence = []
    for name, prologue, groups in CALLERS[isa]:
        start = linked_address(runner, target, 1, nm, name)
        first = locations[start]
        if [row[1] for row in listing[first:first+len(prologue.split())]] != prologue.split():
            raise ValueError(f"{runner}: changed caller frame in {name}")
        for offsets, pattern in groups:
            for offset in offsets:
                cursor = start + offset
                index = locations[cursor]
                for j, pin in enumerate(pattern.split()):
                    addr, raw, decoded = listing[index+j]
                    if addr != cursor:
                        raise ValueError(f"{runner}: instruction gap in {name}")
                    enc = bytes.fromhex(raw)
                    cursor += len(enc)
                    if pin != ENTRY:
                        if raw != pin:
                            raise ValueError(f"{runner}: changed adapter in {name}+{addr-start}")
                        continue
                    branch = BRANCH.match(decoded)
                    if not branch or branch[1] not in CALL_OPS or int(branch[2], 16) != leaf or call_target(
                            isa, addr, enc if isa == "x86_64" else enc[::-1]) != leaf:
                        raise ValueError(f"{runner}: mismatched call in {name}")
                    expected.add(addr)
                    evidence.append(dict(caller=name, offset=addr-start, resume=cursor-start))
    if len(expected) != 22:
        raise ValueError(f"{runner}: missing or overlapping pb-bytes adapters")
    for addr, _, op in listing:
        branch = BRANCH.match(op)
        if branch and not leaf <= addr < leaf+length and leaf <= int(branch[2], 16) < leaf+length:
            if addr not in expected:
                raise ValueError(f"{runner}: unexpected incoming branch at {addr:#x}")
            expected.remove(addr)
    if expected:
        raise ValueError(f"{runner}: missing pb-bytes call")
    return evidence


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "pb-bytes-test.o":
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
    entry = vector_address(runner, system, nm, "_test_pb_bytes" if system == "macos" else "test_pb_bytes")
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
        raise ValueError("expected a pb-bytes image for each ISA")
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
