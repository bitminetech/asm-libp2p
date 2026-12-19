#!/usr/bin/env python3
"""Check connection CLOSE and both callers."""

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
ENTRY = "libp2p_conn_send_close"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {'arm64': 24, 'x86_64': 23, 'riscv64': 24}
CALLERS = {
    "arm64": {
        "libp2p_conn_close": (
            'a9b97bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3 b9400669 7100053f 540002c3 71001d3f 54000282 cb1b0263 a9060fe1 aa1b03e0 910183e1 f9400782 91004383 ?4 528000e9 b9000669 cb1b0263 f90033e3 aa1b03e0 910183e1 9101a3e2 ?4 aa1303e0 f9400781 9101a3e2 ?4 a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8c77bfd d65f03c0',
            ((76, 'bl', 'libp2p_conn_teardown'), (108, 'bl', 'libp2p_conn_handle'), (124, 'bl', 'libp2p_conn_send_close'))),
        "libp2p_drain": (
            "a9b97bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb f9428b73 8b130373 f9428f74 b40005b4 b9400669 340004a9 f9400669 f276013f 54000441 f277013f 54000260 f9400780 91008381 910183e2 ?4 f94033e0 f101001f 54000383 cb1b0263 f90033e3 aa1b03e0 910183e1 9101a3e2 ?4 aa1303e0 f9400781 9101a3e2 ?4 1400000e b9400669 f90033e9 910183e0 9101a3e1 ?4 f94037e0 b40000e0 aa1303e0 ?4 f100081f 540000c0 f100041f 54ffff60 911a4273 d1000694 17ffffd7 91004381 91006380 ?4 a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8c77bfd d65f03c0",
            ((84, 'bl', 'libp2p_room'), (120, 'bl', 'libp2p_conn_handle'), (136, 'bl', 'libp2p_conn_send_close'), (160, 'bl', 'libp2p_conn_live'), (176, 'bl', 'libp2p_drain_conn'), (216, 'bl', 'libp2p_wake_at'))),
    },
    "x86_64": {
        "libp2p_conn_close": (
            '53 55 4154 4155 4156 4157 4883ec38 4889fb 8b4304 83f801 725c 83f807 7357 4c29ff 4889742420 48897c2428 4c89ff 488d742420 498b5608 498d4e10 ?5 c7430407000000 4889d8 4c29f8 4889442420 4c89ff 488d742420 488d542428 ?5 4889df 498b7608 488d542428 ?5 4883c438 415f 415e 415d 415c 5d 5b c3',
            ((59, 'call', 'libp2p_conn_teardown'), (95, 'call', 'libp2p_conn_handle'), (112, 'call', 'libp2p_conn_send_close'))),
        "libp2p_drain": (
            "53 55 4154 4155 4156 4157 4883ec38 498b9f10050000 4c01fb 498baf18050000 4885ed 0f84c0000000 837b0400 0f849a000000 48f7430800040000 0f858c000000 48f7430800020000 744d 498b7e08 498d7620 488d542420 ?5 488b442420 4883f840 7274 4889d8 4c29f8 4889442420 4c89ff 488d742420 488d542428 ?5 4889df 498b7608 488d542428 ?5 eb35 8b4304 4889442420 488d7c2420 488d742428 ?5 488b442428 4885c0 7414 4889df ?5 4883f802 7415 4883f801 74ec 4881c390060000 48ffcd e944ffffff 498d7610 498d7e18 ?5 4883c438 415f 415e 415d 415c 5d 5b c3",
            ((87, 'call', 'libp2p_room'), (127, 'call', 'libp2p_conn_handle'), (144, 'call', 'libp2p_conn_send_close'), (169, 'call', 'libp2p_conn_live'), (187, 'call', 'libp2p_drain_conn'), (227, 'call', 'libp2p_wake_at'))),
    },
    "riscv64": {
        "libp2p_conn_close": (
            '7119 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 84aa 0044e283 4305 0462e263 431d 0262ff63 419482b3 f8ae fc96 8566 188c 008d3603 010d0693 ?4 429d 0054a223 419482b3 f896 8566 188c 18b0 ?4 8526 008d3583 18b0 ?4 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6109 8082',
            ((66, 'jal', 'libp2p_conn_teardown'), (88, 'jal', 'libp2p_conn_handle'), (100, 'jal', 'libp2p_conn_send_close'))),
        "libp2p_drain": (
            "7119 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 510cb483 94e6 518cb903 08090763 0044e283 06028963 0084b283 4002f313 06031363 2002f293 02028d63 008d3503 020d0593 1890 ?4 7546 04000293 04556763 419482b3 f896 8566 188c 18b0 ?4 8526 008d3583 18b0 ?4 a01d 0044e283 f896 1888 18ac ?4 7566 c911 8526 ?4 4289 00550963 4285 fe5509e3 69048493 197d b741 010d0593 018d0513 ?4 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6109 8082",
            ((80, 'jal', 'libp2p_room'), (106, 'jal', 'libp2p_conn_handle'), (118, 'jal', 'libp2p_conn_send_close'), (134, 'jal', 'libp2p_conn_live'), (144, 'jal', 'libp2p_drain_conn'), (176, 'jal', 'libp2p_wake_at'))),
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
        raise ValueError(f"{runner}: missing CLOSE calls")
    return evidence


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "conn-send-close-test.o":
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
    entry = vector_address(runner, system, nm, "_test_conn_send_close" if system == "macos" else "test_conn_send_close")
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
        raise ValueError("expected a connection CLOSE image for each ISA")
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
