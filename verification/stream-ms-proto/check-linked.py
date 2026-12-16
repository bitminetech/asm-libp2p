#!/usr/bin/env python3
"""Check the protocol proposal wrapper, encoder, queue and allocator."""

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
ENTRY = "libp2p_stream_ms_proto"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 21, "x86_64": 24, "riscv64": 26}
CALLERS = {
    "arm64": (
        ("libp2p_stream_propose",
         "a9b87bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3 f9409269 b5000209 91082360 9104c261 910183e2 libp2p_gs_proposal 910183e1 aa1303e0 d28001e2 cb1b0009 a9070be9 aa0103e2 aa1b03e0 9101c3e1 libp2p_stream_ms_out d2400000 1400000a f9409a6a d280110b 9b0b2549 cb1b026a a90627ea aa1b03e0 910183e1 libp2p_stream_ms_proto d2400000 a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8c87bfd d65f03c0"),
    ),
    "x86_64": (
        ("libp2p_stream_propose",
         "53 55 4154 4155 4156 4157 4883ec48 4889fb 488b8320010000 4885c0 7547 498dbf08020000 488db330010000 488d542428 libp2p_gs_proposal 488d742428 4889df ba0f000000 4c29ff 48897c2438 4889542440 4889f2 4c89ff 488d742438 libp2p_stream_ms_out 83f001 eb28 48698b3001000088000000 4801c8 4c29fb 488d742428 48891e 48894608 4c89ff libp2p_stream_ms_proto 83f001 4883c448 415f 415e 415d 415c 5d 5b c3"),
    ),
    "riscv64": (
        ("libp2p_stream_propose",
         "7175 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 84aa 1204b283 02029863 208c8513 13048593 1890 libp2p_gs_proposal 188c 8526 463d 419502b3 e116 e532 862e 8566 010c libp2p_stream_ms_out 00154513 a015 1304b303 08800393 02730333 929a 41948333 f89a fc96 8566 188c libp2p_stream_ms_proto 00154513 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6149 8082"),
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
    if len(expected) != 1:
        raise ValueError(f"{runner}: overlapping entry adapters")
    for addr, _, op in listing:
        branch = BRANCH.match(op)
        if branch and not leaf <= addr < leaf+length and leaf <= int(branch[2], 16) < leaf+length:
            if addr not in expected:
                raise ValueError(f"{runner}: unexpected incoming branch at {addr:#x}")
            expected.remove(addr)
    if expected:
        raise ValueError(f"{runner}: missing stream-ms-proto call")
    return evidence


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "stream-ms-proto-test.o":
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
    entry = vector_address(runner, system, nm, "_test_stream_ms_proto" if system == "macos" else "test_stream_ms_proto")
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
        raise ValueError("expected a stream-ms-proto image for each ISA")
    image = bytes(images[isa]["entry"])
    offsets = {"arm64": (9760, -67936, -67664), "x86_64": (9792, -72896, -72624),
               "riscv64": (7728, -53392, -53152)}
    if len(image) != {"arm64": 84, "x86_64": 120, "riscv64": 104}[isa]:
        raise ValueError("incorrect stream-ms-proto extent")
    leaf = linked_address(runner, args.target, len(image), args.nm, ENTRY)
    if text_bytes(runner, leaf, len(image), args.objdump) != image:
        raise ValueError(f"{runner}: linked bytes disagree with {ENTRY}'s reviewed image")
    test_leaf = vector_address(args.vectors_runner, system, args.nm, ENTRY)
    callees = {}
    for name, distance in zip(("ms_put_proto", "stream_queue", "gs_alloc"), offsets[isa]):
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
