#!/usr/bin/env python3
"""Check remote FIN processing and the mux caller."""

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
ENTRY = "libp2p_stream_remote_fin"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {'arm64': 34, 'x86_64': 35, 'riscv64': 36}
CALLERS = {
    "arm64": {
        "libp2p_mux_end_frame": (
            "a9bf7bfd 910003fd f9405823 8b030003 92800004 f902dc64 f9405c24 b4000184 f942e464 37180124 36100124 "
            "f9400023 8b030000 91028023 91000041 91000062 ?4 14000002 ?4 d2800000 a8c17bfd d65f03c0",
            ((64, 'bl', 'libp2p_stream_remote_fin'), (72, 'bl', 'libp2p_stream_kill'))),
    },
    "x86_64": {
        "libp2p_mux_end_frame": (
            "4883ec08 4c8b86b0000000 4901f8 49c7c1ffffffff 4d8988b8050000 4c8b8eb8000000 4983f900 743b 4d8b88c8050000 "
            "49f7c108000000 7526 49f7c104000000 7422 4c8b06 4c01c7 4989f0 4981c0a0000000 4889d6 4c89c2 ?5 eb05 ?5 31c0 "
            "4883c408 c3",
            ((88, 'call', 'libp2p_stream_remote_fin'), (95, 'call', 'libp2p_stream_kill'))),
    },
    "riscv64": {
        "libp2p_mux_end_frame": (
            "ff010113 00113023 0b05b683 00d506b3 fff00713 5ae6bc23 0b85b703 02070c63 5c86b703 00877793 02079463 "
            "00477793 02078263 0005b683 00d50533 0a058693 00060593 00068613 ?4 0080006f ?4 00000513 00013083 01010113 "
            "00008067",
            ((72, 'jal', 'libp2p_stream_remote_fin'), (80, 'jal', 'libp2p_stream_kill'))),
    },
}


def caller_edge(runner, target, isa, leaf, length, nm, listing):
    locations = {addr: j for j, (addr, _, _) in enumerate(listing)}
    expected = set()
    evidence = []
    for name, (pattern, links) in CALLERS[isa].items():
        start = linked_address(runner, target, 1, nm, name)
        pos = locations[start]
        for j, spec in enumerate(pattern.split()):
            actual = listing[pos+j][1]
            if spec != actual and spec != "?" + str(len(actual)//2):
                raise ValueError(f"{runner}: {name} instruction {j} differs")
        for offset, op, callee in links:
            addr, raw, decoded = listing[locations[start+offset]]
            enc = bytes.fromhex(raw)
            branch = BRANCH.match(decoded)
            dest = linked_address(runner, target, 1, nm, callee)
            if not branch or branch[1].rstrip("q") != op or int(branch[2],16) != dest or call_target(
                    isa, addr, enc if isa == "x86_64" else enc[::-1]) != dest:
                raise ValueError(f"{runner}: {name}+{offset} does not call {callee}")
            if callee == ENTRY:
                expected.add(addr)
                evidence.append(dict(caller=name, offset=offset))
    for addr, _, op in listing:
        branch = BRANCH.match(op)
        if branch and not leaf <= addr < leaf+length and leaf <= int(branch[2],16) < leaf+length:
            if addr not in expected:
                raise ValueError(f"{runner}: unexpected incoming branch at {addr:#x}")
            expected.remove(addr)
    if expected:
        raise ValueError(f"{runner}: missing FIN calls")
    return evidence


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "stream-remote-fin-test.o":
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
    entry = vector_address(runner, system, nm, "_test_stream_remote_fin" if system == "macos" else "test_stream_remote_fin")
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
        raise ValueError("expected a remote FIN image for each ISA")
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
