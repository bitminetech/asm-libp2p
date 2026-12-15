#!/usr/bin/env python3
"""Check remote FIN processing and both transport callers."""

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
            "a9b87bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3 f942de69 9280000a f902de6a b100053f 54000420 aa0903e0 f90033e0 f9003be3 aa1b03e0 910183e1 9101a3e2 ?4 f94037e0 f9403be3 8b000360 aa0003f4 b9400689 34000289 f942e675 f27d02bf 540000a0 aa1403e0 d28000e1 ?4 1400000d f27e02bf 54000160 cb1b0283 f90033e3 aa1b03e0 910183e1 9101a3e2 ?4 aa1403e0 f9400781 9101a3e2 ?4 a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8c87bfd d65f03c0",
            ((76, 'bl', 'libp2p_stream_at'), (124, 'bl', 'libp2p_stream_kill'), (160, 'bl', 'libp2p_stream_handle'), (176, 'bl', 'libp2p_stream_remote_fin'))),
        "libp2p_q_fin": (
            "a9b97bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb f9400800 f90033e0 aa1b03e0 910183e1 9101a3e2 ?4 f94037e0 b4000160 8b000373 f90033e0 aa1b03e0 910183e1 9101a3e2 ?4 aa1303e0 f9400781 9101a3e2 ?4 a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8c77bfd d65f03c0",
            ((48, 'bl', 'libp2p_qstream_of'), (80, 'bl', 'libp2p_stream_handle'), (96, 'bl', 'libp2p_stream_remote_fin'))),
    },
    "x86_64": {
        "libp2p_mux_end_frame": (
            "53 55 4154 4155 4156 4157 4883ec48 4889fb 488bbbb8050000 48c783b8050000ffffffff 4883ffff 0f8497000000 48897c2420 4889742430 4889542438 4c89ff 488d742420 488d542428 ?5 488b442428 488b7c2420 488b742430 488b542438 4c01f8 4889c5 837d0400 7456 4c8ba3c8050000 49f7c408000000 740f 4889ef be07000000 ?5 eb37 49f7c404000000 742e 4889e8 4c29f8 4889442420 4c89ff 488d742420 488d542428 ?5 4889ef 498b7608 488d542428 ?5 4883c448 415f 415e 415d 415c 5d 5b c3",
            ((73, 'call', 'libp2p_stream_at'), (134, 'call', 'libp2p_stream_kill'), (174, 'call', 'libp2p_stream_handle'), (191, 'call', 'libp2p_stream_remote_fin'))),
        "libp2p_q_fin": (
            "53 55 4154 4155 4156 4157 4883ec38 488b7f10 48897c2420 4c89ff 488d742420 488d542428 ?5 488b442428 4885c0 742c 498d1c07 4889442420 4c89ff 488d742420 488d542428 ?5 4889df 498b7608 488d542428 ?5 4883c438 415f 415e 415d 415c 5d 5b c3",
            ((36, 'call', 'libp2p_qstream_of'), (73, 'call', 'libp2p_stream_handle'), (90, 'call', 'libp2p_stream_remote_fin'))),
    },
    "riscv64": {
        "libp2p_mux_end_frame": (
            "7175 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 84aa 5b84b283 537d 5a64bc23 04628f63 8516 f8aa e136 8566 188c 18b0 ?4 7566 668a 9566 892a 00496283 02028f63 5c84b983 0089f293 00028763 854a 459d ?4 a01d 0049f293 02028063 419902b3 f896 8566 188c 18b0 ?4 854a 008d3583 18b0 ?4 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6149 8082",
            ((56, 'jal', 'libp2p_stream_at'), (92, 'jal', 'libp2p_stream_kill'), (118, 'jal', 'libp2p_stream_handle'), (130, 'jal', 'libp2p_stream_remote_fin'))),
        "libp2p_q_fin": (
            "7119 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 6908 f8aa 8566 188c 18b0 ?4 7566 cd19 00ac84b3 f8aa 8566 188c 18b0 ?4 8526 008d3583 18b0 ?4 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6109 8082",
            ((38, 'jal', 'libp2p_qstream_of'), (58, 'jal', 'libp2p_stream_handle'), (70, 'jal', 'libp2p_stream_remote_fin'))),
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
