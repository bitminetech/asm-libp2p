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
            "a9af7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3 f942de69 9280000a f902de6a "
            "b100053f 54000cc0 aa0903e0 f90033e0 f9003be3 aa1b03e0 910183e1 9101a3e2 ?4 f94037e0 f9403be3 8b000360 "
            "aa0003f4 b9400689 34000b29 f942e675 f27d02bf 54000940 aa1403e0 910183e1 cb1b0009 f9000029 f9409c0a "
            "f940900b a900ac2a f942936c cb0c0129 d28de9ca f2ba6f4a f2c0002a 9b0a7d29 d3459129 f9000c29 f9400409 "
            "f9428b6a d280d20b 9b0b2929 f9001029 8b09036a f942fd4b f943054d a907342b f942dd4b f900402b f940380a "
            "f9403c0b a9062c2a d2802e0d 9117c129 9b0d316e 9101c1ce b100057f 9a8e012e 9b0d314f 9101e1ef b100055f "
            "9a8f03ef a902bc2e f9400c09 f940300a a9042829 f9403409 b940000a a9052829 f9001c3f f9401009 d1000529 "
            "f100053f 540001c8 f9401c09 b100053f 54000160 d280170a f9429b6b 9b0a2d29 f9001c29 8b090369 f940292a "
            "f9402d2b a908ac2a f9402529 f9004c29 aa1b03e0 f9402c29 f9400c2a aa098149 d28000ea a90a2829 f9400782 ?4 "
            "1400000d f27e02bf 54000160 cb1b0283 f90033e3 aa1b03e0 910183e1 9101a3e2 ?4 aa1403e0 f9400781 9101a3e2 ?4 "
            "a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8d17bfd d65f03c0",
            ((76, 'bl', 'libp2p_stream_at'), (400, 'bl', 'libp2p_stream_kill'), (436, 'bl', 'libp2p_stream_handle'), (452, 'bl', 'libp2p_stream_remote_fin'))),
    },
    "x86_64": {
        "libp2p_mux_end_frame": (
            "53 55 4154 4155 4156 4157 4881ecd8000000 4889fb 488bbbb8050000 48c783b8050000ffffffff 4883ffff "
            "0f84f7010000 48897c2420 4889742430 4889542438 4c89ff 488d742420 488d542428 ?5 488b442428 488b7c2420 "
            "488b742430 488b542438 4c01f8 4889c5 837d0400 0f84b2010000 4c8ba3c8050000 49f7c408000000 0f8467010000 "
            "4889ef 488d742420 4889f8 4c29f8 488906 488b8f38010000 48894e08 488b8f20010000 48894e10 4d8b8720050000 "
            "4c29c0 48b94e6f7ad301000000 480fafc1 48c1e805 89c0 48894618 4869470890060000 49038710050000 48894620 "
            "498b8c07f8050000 48894e70 498b8c0708060000 48894e78 498b8c07b8050000 48898e80000000 4805f0050000 488b4f78 "
            "48894e68 4869d170010000 498d541070 4883f9ff 480f44d0 48895628 31c0 488b4f70 48894e60 4869d170010000 "
            "498d541078 4883f9ff 480f44d0 48895630 48894638 488b4718 48894640 488b4760 48894648 488b4768 48894650 8b07 "
            "48894658 488b4720 4883e801 4883f801 7740 488b4738 4883f8ff 7436 4869c0b8000000 49038730050000 48894638 "
            "498b4c0750 48898e88000000 498b4c0758 48898e90000000 498b4c0748 48898e98000000 4c89ff 488b4658 48c1e020 "
            "480b4618 488986a0000000 48c786a800000007000000 498b5608 ?5 eb37 49f7c404000000 742e 4889e8 4c29f8 "
            "4889442420 4c89ff 488d742420 488d542428 ?5 4889ef 498b7608 488d542428 ?5 4881c4d8000000 415f 415e 415d "
            "415c 5d 5b c3",
            ((76, 'call', 'libp2p_stream_at'), (489, 'call', 'libp2p_stream_kill'), (529, 'call', 'libp2p_stream_handle'), (546, 'call', 'libp2p_stream_remote_fin'))),
    },
    "riscv64": {
        "libp2p_mux_end_frame": (
            "712d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 84aa 5b84b283 537d 5a64bc23 18628463 "
            "8516 f8aa e136 8566 188c 18b0 ?4 7566 668a 9566 892a 00496283 16028463 5c84b983 0089f293 12028c63 854a "
            "188c 419502b3 0055b023 13853303 0065b423 12053303 0065b823 520cb383 407282b3 001d3337 7a730313 0332 "
            "f4e30313 026282b3 02ee 0202d293 0055bc23 00853283 69000313 026282b3 510cb303 929a 0255b023 005c8333 "
            "5f833603 f9b0 60833603 fdb0 5b833603 e1d0 5f028293 567d 17000693 07853303 0665b423 00c30763 02d302b3 929e "
            "07028293 0255b423 4281 07053303 0665b023 00c30763 02d302b3 929e 07828293 0255b823 0205bc23 01853283 "
            "0455b023 06053283 0455b423 06853283 0455b823 00056283 0455bc23 02053283 12fd 4305 02536c63 03853283 "
            "02c28863 0b800313 026282b3 530cb303 929a 0255bc23 92e6 0502b303 0865b423 0582b303 0865b823 0482b303 "
            "0865bc23 8566 0585b283 0185b303 1282 0062e2b3 0a55b023 429d 0a55b423 008d3603 ?4 a01d 0049f293 02028063 "
            "419902b3 f896 8566 188c 18b0 ?4 854a 008d3583 18b0 ?4 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 "
            "6cc6 6d66 7d86 6115 8082",
            ((56, 'jal', 'libp2p_stream_at'), (390, 'jal', 'libp2p_stream_kill'), (416, 'jal', 'libp2p_stream_handle'), (428, 'jal', 'libp2p_stream_remote_fin'))),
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
