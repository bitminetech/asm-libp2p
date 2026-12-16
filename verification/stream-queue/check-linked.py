#!/usr/bin/env python3
"""Check the stream queue, allocator and all three callers."""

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
ENTRY = "libp2p_stream_queue"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 38, "x86_64": 41, "riscv64": 41}
CALLERS = {
    "arm64": (
        ("libp2p_on_stream_write",
         "a9b87bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3 91004261 aa1b03e0 910183e2 libp2p_app_stream f94033e0 b4000300 8b000360 aa0003f4 f9400e89 d280050a ea0a013f 54000241 f9400e75 f9403689 8b150129 f9416b6a eb0a013f 54000128 a90657ff cb1b0289 f9003be9 aa1b03e0 910183e1 91008262 libp2p_stream_queue b4000080 aa1403e0 d2800081 libp2p_stream_abort a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8c87bfd d65f03c0"),
        ("libp2p_stream_ms_out",
         "a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3 92400829 927df021 a90627e2 910183e0 9101c3e2 libp2p_ms_put f9403be9 a90627ff cb1b0269 f9003be9 aa1b03e0 910183e1 9101e3e2 libp2p_stream_queue d2400000 a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8d07bfd d65f03c0"),
        ("libp2p_stream_ms_proto",
         "a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3 92400829 927df021 a90627e2 910183e0 9101c3e2 libp2p_ms_put_proto f9403be9 a90627ff cb1b0269 f9003be9 aa1b03e0 910183e1 9101e3e2 libp2p_stream_queue d2400000 a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8d07bfd d65f03c0"),
    ),
    "x86_64": (
        ("libp2p_on_stream_write",
         "53 55 4154 4155 4156 4157 4883ec48 4889fb 488d7310 4c89ff 488d542420 libp2p_app_stream 488b442420 4885c0 745f 4c01f8 4889c5 48f7451828000000 754f 4c8b6318 488b4568 4c01e0 493b87d0020000 772e 488b442420 4889442430 48c744242000000000 4c89642428 4c89ff 488d742420 488d5320 libp2p_stream_queue 4885c0 740d 4889ef be04000000 libp2p_stream_abort 4883c448 415f 415e 415d 415c 5d 5b c3"),
        ("libp2p_stream_ms_out",
         "53 55 4154 4155 4156 4157 4881ecc8000000 4889fb 4889f0 83e007 4883e6f8 4889542420 4889442428 488d7c2420 488d542430 libp2p_ms_put 488b442430 48c744242000000000 4889442428 4c29fb 48895c2430 4c89ff 488d742420 488d542438 libp2p_stream_queue 83f001 4881c4c8000000 415f 415e 415d 415c 5d 5b c3"),
        ("libp2p_stream_ms_proto",
         "53 55 4154 4155 4156 4157 4881ecc8000000 4889fb 4889f0 83e007 4883e6f8 4889542420 4889442428 488d7c2420 488d542430 libp2p_ms_put_proto 488b442430 48c744242000000000 4889442428 4c29fb 48895c2430 4c89ff 488d742420 488d542438 libp2p_stream_queue 83f001 4881c4c8000000 415f 415e 415d 415c 5d 5b c3"),
    ),
    "riscv64": (
        ("libp2p_on_stream_write",
         "7175 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 84aa 01048593 8566 1890 libp2p_app_stream 7546 c131 9566 892a 01893283 0282f293 02029b63 0184b983 06893283 92ce 2d0cb303 00536e63 f882 fcce 419902b3 e116 8566 188c 02048613 libp2p_stream_queue c509 854a 4591 libp2p_stream_abort 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6149 8082"),
        ("libp2p_stream_ms_out",
         "716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 84aa 0075f293 99e1 f8b2 fc96 1888 0110 libp2p_ms_put 628a f882 fc96 419482b3 e116 8566 188c 0130 libp2p_stream_queue 00154513 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6151 8082"),
        ("libp2p_stream_ms_proto",
         "716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 84aa 0075f293 99e1 f8b2 fc96 1888 0110 libp2p_ms_put_proto 628a f882 fc96 419482b3 e116 8566 188c 0130 libp2p_stream_queue 00154513 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6151 8082"),
    ),
}


def caller_edge(runner, target, isa, leaf, length, nm, listing, objdump):
    locations = {addr: j for j, (addr, _, _) in enumerate(listing)}
    expected = set()
    evidence = []
    for name, pattern in CALLERS[isa]:
        start = linked_address(runner, target, 1, nm, name)
        first = locations[start]
        cursor = start
        for j, pin in enumerate(pattern.split()):
            addr, raw, decoded = listing[first+j]
            if addr != cursor:
                raise ValueError(f"{runner}: instruction gap in {name}")
            enc = bytes.fromhex(raw)
            cursor += len(enc)
            if not pin.startswith("libp2p_"):
                if raw != pin:
                    raise ValueError(f"{runner}: changed adapter in {name}+{addr-start}")
                continue
            dest = linked_address(runner, target, 1, nm, pin)
            branch = BRANCH.match(decoded)
            if not branch or branch[1] not in CALL_OPS or int(branch[2], 16) != dest or call_target(
                    isa, addr, enc if isa == "x86_64" else enc[::-1]) != dest:
                raise ValueError(f"{runner}: mismatched call to {pin} in {name}")
            if pin == ENTRY:
                expected.add(addr)
                evidence.append(dict(caller=name, offset=addr-start, resume=cursor-start))
    if len(expected) != 3:
        raise ValueError(f"{runner}: overlapping entry adapters")
    for addr, _, op in listing:
        branch = BRANCH.match(op)
        if branch and not leaf <= addr < leaf+length and leaf <= int(branch[2], 16) < leaf+length:
            if addr not in expected:
                raise ValueError(f"{runner}: unexpected incoming branch at {addr:#x}")
            expected.remove(addr)
    if expected:
        raise ValueError(f"{runner}: missing stream-queue call")
    return evidence


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "stream-queue-test.o":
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
    entry = vector_address(runner, system, nm, "_test_stream_queue" if system == "macos" else "test_stream_queue")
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
        raise ValueError("expected a stream-queue image for each ISA")
    image = bytes(images[isa]["entry"])
    offsets = {"arm64": (272,), "x86_64": (272,), "riscv64": (240,)}
    if len(image) != {"arm64": 152, "x86_64": 148, "riscv64": 164}[isa]:
        raise ValueError("incorrect stream-queue extent")
    leaf = linked_address(runner, args.target, len(image), args.nm, ENTRY)
    if text_bytes(runner, leaf, len(image), args.objdump) != image:
        raise ValueError(f"{runner}: linked bytes disagree with {ENTRY}'s reviewed image")
    test_leaf = vector_address(args.vectors_runner, system, args.nm, ENTRY)
    callees = {}
    for name, distance in zip(("gs_alloc",), offsets[isa]):
        symbol = "libp2p_" + name
        body = bytes(images[isa][name])
        base = linked_address(runner, args.target, len(body), args.nm, symbol)
        test = vector_address(args.vectors_runner, system, args.nm, symbol)
        if not body or leaf - base != distance or test_leaf - test != distance:
            raise ValueError(f"{runner}: wrong relative address for {symbol}")
        for path, address in ((runner, base), (args.vectors_runner, test)):
            if text_bytes(path, address, len(body), args.objdump) != body:
                raise ValueError(f"{path}: wrong callee image for {symbol}")
        callees[symbol] = {"address": base, "image_sha256": hashlib.sha256(body).hexdigest()}
    check_vector_entry(args.vectors_runner, system, isa, image, args.nm, args.objdump)
    listing = disassembly(runner, args.objdump, isa)
    decoded = tuple(op for address, _, op in listing if leaf <= address < leaf + len(image))
    if len(decoded) != LENGTHS[isa]:
        raise ValueError(f"{runner}: unexpected decoded instructions {decoded}")
    print(json.dumps({
        "target": args.target, "entry": ENTRY, "address": leaf, "callees": callees,
        "image_bytes": len(image), "decoded_instructions": len(decoded),
        "image_sha256": hashlib.sha256(image).hexdigest(),
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "vectors_sha256": hashlib.sha256(args.vectors_runner.read_bytes()).hexdigest(),
        "calls": caller_edge(runner, args.target, isa, leaf, len(image), args.nm, listing, args.objdump),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
