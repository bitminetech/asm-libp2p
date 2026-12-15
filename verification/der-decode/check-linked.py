#!/usr/bin/env python3
"""Bind DER signature decoding, both nested calls and the direct vector runner."""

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
ENTRY = "libp2p_der_decode"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 53, "x86_64": 49, "riscv64": 55}
INTEGER = "libp2p_der_get"
NESTED = {"arm64": (256, 116, 152), "x86_64": (224, 121, 163), "riscv64": (256, 124, 160)}

CALLS = {
    "arm64": (
        ("libp2p_verify_static", "a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10383ff aa0003f3 aa0103f4 aa0203f5 aa0303f6 aa0403f7 aa0503f8", 1240,
         "540000a2 38696aca 3829680a 91000529 17fffffb 910143e1 d2800109 a9002437 d2800809 f9000829 9102c3e2 9101c3e3", "b5000220 f9405be0 b40001e0 910243e0"),
    ),
    "riscv64": (
        ("libp2p_verify_static", "7141 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 84aa 892e", 730,
         "00550333 00730023 0285 b7ed 018c 0155b023 42a1 0055b423 04000293 0055b823 1210 1194", "e505 7512 c115 0208"),
    ),
    "x86_64": (
        ("libp2p_verify_static", "53 55 4154 4155 4156 4157 4881eca8010000 4889fb 4889f5 4989d4 4989cd 4c890424 4c894c2408", 1662,
         "4c39c1 730d 418a440d00 88040f 48ffc1 ebee 488d742470 4c8906 48c7460808000000 48c7461040000000 488d9424d0000000 488d8c2490000000", "4885c0 755d 4883bc24d000000000 7452 488dbc24b0000000"),
    ),
}


def verify_nested(binary, isa, decoder, integer, entry, body, objdump):
    distance, first, second = NESTED[isa]
    if integer != decoder - distance or text_bytes(binary, integer, len(body), objdump) != body:
        raise ValueError(f"{binary}: linked integer decoder or placement changed")
    width = 5 if isa == "x86_64" else 4
    for offset in (first, second):
        site = decoder + offset
        code = text_bytes(binary, site, width, objdump)
        if code != entry[offset:offset + width] or call_target(isa, site, code) != integer:
            raise ValueError(f"{binary}: nested call at {site:#x} does not reach the checked decoder")


def caller_edge(runner, target, isa, leaf, length, nm, listing):
    indices = {address: index for index, (address, _, _) in enumerate(listing)}
    expected = {}
    for symbol, frame, offset, setup, after in CALLS[isa]:
        caller = linked_address(runner, target, 1, nm, symbol)
        prefix, args, suffix = frame.split(), setup.split(), after.split()
        start, site = indices[caller], indices[caller + offset]
        expected[caller + offset] = (symbol, offset, setup, after)
        if ([raw for _, raw, _ in listing[start:start + len(prefix)]] != prefix
                or [raw for _, raw, _ in listing[site - len(args):site]] != args
                or [raw for _, raw, _ in listing[site + 1:site + 1 + len(suffix)]] != suffix):
            raise ValueError(f"{runner}: changed signature arguments or continuation in {symbol}")

    edges = []
    for index, (address, encoding, operation) in enumerate(listing):
        if leaf <= address < leaf + length:
            continue
        branch = BRANCH.match(operation)
        if not branch or not leaf <= int(branch[2], 16) < leaf + length:
            continue
        if int(branch[2], 16) != leaf or branch[1] not in CALL_OPS or address not in expected:
            raise ValueError(f"{runner}: unexpected branch into {ENTRY} at {address:#x}")
        size = 5 if isa == "x86_64" else 4
        encoded = bytes.fromhex(encoding)
        encoded = encoded if isa == "x86_64" else encoded[::-1]
        if len(encoded) != size or call_target(isa, address, encoded) != leaf:
            raise ValueError(f"{runner}: encoded call at {address:#x} does not reach {ENTRY}")
        symbol, offset, setup, after = expected.pop(address)
        edges.append({"caller": symbol, "offset": offset,
                      "setup": setup, "result": after})
    if expected:
        raise ValueError(f"{runner}: missing the original calls to {ENTRY}")
    return edges


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "der-decode-test.o":
            raise ValueError(f"{runner}: expected one map definition of {symbol} in the vector object")
        return int(found[0][0], 16)
    symbols = subprocess.check_output([nm, "--defined-only", str(runner)], text=True)
    found = re.findall(r"^([0-9a-fA-F]+)\s+[tT]\s+" + re.escape(symbol) + r"$",
                       symbols, re.M)
    if len(found) != 1:
        raise ValueError(f"{runner}: expected one definition of {symbol}")
    return int(found[0], 16)


def check_vector_entry(runner, system, isa, model, body, nm, objdump):
    leaf = vector_address(runner, system, nm, ENTRY)
    integer = vector_address(runner, system, nm, INTEGER)
    verify_nested(runner, isa, leaf, integer, model, body, objdump)
    entry = vector_address(runner, system, nm, "_test_der_decode" if system == "macos" else "test_der_decode")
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
    if set(images) != set(CALLS):
        raise ValueError("expected three independently pinned images")
    image = bytes(images[isa]["decoder"])
    body = bytes(images[isa]["integer"])
    leaf = linked_address(runner, args.target, len(image), args.nm, ENTRY)
    if text_bytes(runner, leaf, len(image), args.objdump) != image:
        raise ValueError(f"{runner}: linked bytes disagree with {ENTRY}'s reviewed image")
    integer = linked_address(runner, args.target, len(body), args.nm, INTEGER)
    verify_nested(runner, isa, leaf, integer, image, body, args.objdump)
    check_vector_entry(args.vectors_runner, system, isa, image, body, args.nm, args.objdump)
    listing = disassembly(runner, args.objdump, isa)
    decoded = tuple(op for address, _, op in listing if leaf <= address < leaf + len(image))
    if len(decoded) != LENGTHS[isa]:
        raise ValueError(f"{runner}: unexpected decoded instructions {decoded}")
    print(json.dumps({
        "target": args.target, "entry": ENTRY, "address": leaf,
        "callee": INTEGER, "callee_address": integer, "callee_sha256": hashlib.sha256(body).hexdigest(),
        "nested_offsets": NESTED[isa][1:],
        "image_bytes": len(image), "decoded_instructions": len(decoded),
        "image_sha256": hashlib.sha256(image).hexdigest(),
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "vectors_sha256": hashlib.sha256(args.vectors_runner.read_bytes()).hexdigest(),
        "calls": caller_edge(runner, args.target, isa, leaf, len(image), args.nm, listing),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
