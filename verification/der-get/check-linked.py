#!/usr/bin/env python3
"""Bind DER integer reading, its two calls and the direct vector runner."""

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
ENTRY = "libp2p_der_get"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 64, "x86_64": 62, "riscv64": 61}

# Check the complete decoder around both direct calls, including its frame.
CALLS = {
    "arm64": (
        ("libp2p_der_decode", "a9bb7bfd 910003fd", 116,
         "a9bb7bfd 910003fd f9400429 f100213f 54000523 f9400829 f101013f 540004c3 a9038be0 f90027e3 f9400029 f100213f 54000463 f101213f 54000428 3940000a 7100c15f 540003c1 3940040a d100092b eb0b015f 54000341 d280004a a9012be9 d2800109 d280040a a9022be9 910043e1 9100c3e2",
         "f9401be9 b4000209 f9000fe9 f9401fe0 910043e1 9100c3e2 f94027e3 91008063"),
        ("libp2p_der_decode", "a9bb7bfd 910003fd", 152,
         "f9401be9 b4000209 f9000fe9 f9401fe0 910043e1 9100c3e2 f94027e3 91008063",
         "f9401be9 f9400bea eb0a013f 540000a1 d2800029 14000004 d2800020 14000005 d2800009 f94023e2 f9000049 d2800000 a8c57bfd d65f03c0"),
    ),
    "riscv64": (
        ("libp2p_der_decode", "fb010113 04113023", 124,
         "fb010113 04113023 0085b283 00800313 0a62e463 0105b283 04000313 0862ee63 02a13423 02c13823 02d13c23 0005b283 00800313 0862e663 04800313 08536263 00054303 03000393 06731c63 00154303 ffe28393 06731663 00513023 00200293 00513423 00800293 00513823 02000293 00513c23 00010593 02010613",
         "02013283 02028e63 00513423 02813503 00010593 02010613 03813683 02068693"),
        ("libp2p_der_decode", "fb010113 04113023", 160,
         "02013283 02028e63 00513423 02813503 00010593 02010613 03813683 02068693",
         "02013283 00013303 00629a63 00100293 0100006f 00100513 0140006f 00000293 03013603 00563023 00000513 04013083 05010113 00008067"),
    ),
    "x86_64": (
        ("libp2p_der_decode", "4883ec48 48837e0808", 121,
         "4883ec48 48837e0808 0f82ab000000 48837e1040 0f82a0000000 48897c2428 4889542430 48894c2438 4c8b06 4983f808 0f828b000000 4983f848 0f8781000000 803f30 757c 0fb64701 4d8d48fe 4c39c8 756f 4c890424 48c744240802000000 48c744241008000000 48c744241820000000 4889e6 488d542420",
         "488b442420 4885c0 7439 4889442408 488b7c2428 4889e6 488d542420 488b4c2438 4883c120"),
        ("libp2p_der_decode", "4883ec48 48837e0808", 163,
         "488b442420 4885c0 7439 4889442408 488b7c2428 4889e6 488d542420 488b4c2438 4883c120",
         "488b442420 483b0424 750e b801000000 eb09 b801000000 eb0c 31c0 488b542430 488902 31c0 4883c448 c3"),
    ),
}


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
            raise ValueError(f"{runner}: changed DER integer arguments or continuation in {symbol}")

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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "der-get-test.o":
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
    entry = vector_address(runner, system, nm, "_test_der_get" if system == "macos" else "test_der_get")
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
