#!/usr/bin/env python3
"""Check the invalid-message counter, IEEE-754 update and input adapters."""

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
ENTRY = "libp2p_score_invalid"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {'arm64': 29, 'x86_64': 39, 'riscv64': 136}
SETUP = {
    'arm64': 'a90607e0 d2800029 f9003be9 aa1b03e0 910183e1',
    'x86_64': '48897c2420 4889742428 48c744243001000000 4c89ff 488d742420',
    'riscv64': 'f8aa fcae 4285 e116 8566 188c',
}
CALLERS = {
    'arm64': (
        ('libp2p_rpc_msg', 1268, 'a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb', '910a03ff'),
        ('libp2p_score_duplicate', 244, 'a9b87bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb', 'a94573fb'),
        ('libp2p_score_rejected', 60, 'a9b87bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb', 'b40001d5'),
        ('libp2p_score_rejected', 108, 'a9b87bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb', 'd10006d6'),
        ('libp2p_on_partial_score', 312, 'a9a77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb', 'a94573fb'),
    ),
    'x86_64': (
        ('libp2p_rpc_msg', 1597, '53 55 4154 4155 4156 4157 4881ec48020000', '4881c448020000'),
        ('libp2p_score_duplicate', 244, '53 55 4154 4155 4156 4157 4883ec48', '4883c448'),
        ('libp2p_score_rejected', 50, '53 55 4154 4155 4156 4157 4883ec48', '4d85e4'),
        ('libp2p_score_rejected', 124, '53 55 4154 4155 4156 4157 4883ec48', '49ffcd'),
        ('libp2p_on_partial_score', 314, '53 55 4154 4155 4156 4157 4881ec58010000', '4881c458010000'),
    ),
    'riscv64': (
        ('libp2p_rpc_msg', 846, 'd7010113 e006 e422 e826 ec4a f04e f452', '6082'),
        ('libp2p_score_duplicate', 184, '7175 e006 e422 e826 ec4a f04e f452', '6082'),
        ('libp2p_score_rejected', 46, '7175 e006 e422 e826 ec4a f04e f452', '02098663'),
        ('libp2p_score_rejected', 86, '7175 e006 e422 e826 ec4a f04e f452', '1a7d'),
        ('libp2p_on_partial_score', 224, '7125 e006 e422 e826 ec4a f04e f452', '6082'),
    ),
}


def caller_edge(runner, target, isa, leaf, length, nm, listing, objdump):
    locations = {addr: j for j, (addr, _, _) in enumerate(listing)}
    expected = set()
    evidence = []
    setup = SETUP[isa].split()
    for name, offset, frame, follow in CALLERS[isa]:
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
    if len(expected) != 5:
        raise ValueError(f"{runner}: overlapping entry adapters")
    for addr, _, op in listing:
        branch = BRANCH.match(op)
        if branch and not leaf <= addr < leaf+length and leaf <= int(branch[2], 16) < leaf+length:
            if addr not in expected:
                raise ValueError(f"{runner}: unexpected incoming branch at {addr:#x}")
            expected.remove(addr)
    if expected:
        raise ValueError(f"{runner}: missing invalid-message call")
    return evidence


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "score-invalid-test.o":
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
    entry = vector_address(runner, system, nm, "_test_score_invalid" if system == "macos" else "test_score_invalid")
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
        raise ValueError("expected a invalid-message image for each ISA")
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
