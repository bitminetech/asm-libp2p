#!/usr/bin/env python3
"""Check the CONNECTED dispatcher, TCP proposal and handler."""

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
ENTRY = "libp2p_on_connected"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {'arm64': 40, 'x86_64': 41, 'riscv64': 45}
literal_address = runpy.run_path(str(ROOT / "verification/ms-is/check-linked.py"))["literal_address"]
dispatch = runpy.run_path(str(ROOT / "verification/on-datagram/check-linked.py"))
CALLERS = {
    'arm64': (84, "f100093f 540000c1 aa0003e2 aa1b03e0 10f7a501", "1400006f", 1, 532),
    'x86_64': (54, "4883f802 7514 4889fa 4c89ff 488d352ae6feff", 'eb2b', 6, 450),
    'riscv64': (72, "4309 00659b63 862a 8566 ffff3597 c5058593", "a2b1", 11, 408),
}


def caller_edge(runner, target, isa, leaf, length, nm, listing, objdump):
    locations = {addr: j for j, (addr, _, _) in enumerate(listing)}
    name = 'libp2p_event'
    start = linked_address(runner, target, 1, nm, name)
    offset, setup, follow, reg, end = CALLERS[isa]
    pos = locations[start + offset]
    addr, raw, decoded = listing[pos]
    before = listing[pos-len(setup.split()):pos]
    after = listing[pos+1:pos+1+len(follow.split())]
    if [r[1] for r in before] != setup.split() or [r[1] for r in after] != follow.split():
        raise ValueError(f'{runner}: changed inputs or status handling')
    for key, pc in (("PROLOGUE", start), ("EPILOGUE", start+end)):
        seq = dispatch[key][isa].split()
        index = locations[pc]
        if [row[1] for row in listing[index:index+len(seq)]] != seq:
            raise ValueError(f'{runner}: unexpected event frame or return')
    if isa == "x86_64" and listing[locations[start+104]][1] != "e955010000":
        raise ValueError(f'{runner}: unexpected shared return jump')
    table = literal_address(isa, before[4:], reg)
    proposals = b'\x13/multistream/1.0.0\n\x07/noise\n' + bytes(4)
    if table % 8 or text_bytes(runner, table, len(proposals), objdump) != proposals:
        raise ValueError(f'{runner}: different proposal frames')
    enc = bytes.fromhex(raw)
    branch = BRANCH.match(decoded)
    if not branch or branch[1] not in CALL_OPS or int(branch[2],16) != leaf or call_target(
            isa, addr, enc if isa == "x86_64" else enc[::-1]) != leaf:
        raise ValueError(f'{runner}: mismatched call in {name}')
    expected = {addr}
    evidence = [dict(caller=name, offset=offset, proposals=table)]
    for addr, _, op in listing:
        branch = BRANCH.match(op)
        if branch and not leaf <= addr < leaf+length and leaf <= int(branch[2],16) < leaf+length:
            if addr not in expected:
                raise ValueError(f"{runner}: unexpected incoming branch at {addr:#x}")
            expected.remove(addr)
    if expected:
        raise ValueError(f"{runner}: missing CONNECTED handler call")
    return evidence


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "on-connected-test.o":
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
    entry = vector_address(runner, system, nm, "_test_on_connected" if system == "macos" else "test_on_connected")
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
        raise ValueError("expected a QUIC config image for each ISA")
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
