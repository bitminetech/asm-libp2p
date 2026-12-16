#!/usr/bin/env python3
"""Bind the reviewed leaf and the two multistream caller paths to the linked images."""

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
ENTRY = "libp2p_ms_put"
BRANCH = re.compile(r"^(callq?|bl|jal|j|jmpq?|b) (?:ra, )?(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 23, "x86_64": 24, "riscv64": 24}

# Exact frames, slice setup, result consumers, copy loops and returns.
# Relocatable calls are checked against the actual linked symbol addresses.
CALLS = {
    "arm64": (52,
              "a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb "
              "aa0003f3 92400829 927df021 a90627e2 910183e0 9101c3e2",
              "f9403be9 a90627ff cb1b0269 f9003be9 aa1b03e0 910183e1 9101e3e2 libp2p_stream_queue d2400000",
              "a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8d07bfd d65f03c0"),
    "x86_64": (50,
               "53 55 4154 4155 4156 4157 4881ecc8000000 4889fb 4889f0 83e007 4883e6f8 "
               "4889542420 4889442428 488d7c2420 488d542430",
               "488b442430 48c744242000000000 4889442428 4c29fb 48895c2430 4c89ff 488d742420 488d542438 libp2p_stream_queue 83f001",
               "4881c4c8000000 415f 415e 415d 415c 5d 5b c3"),
    "riscv64": (44,
                "716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee "
                "84aa 0075f293 99e1 f8b2 fc96 1888 0110",
                "628a f882 fc96 419482b3 e116 8566 188c 0130 libp2p_stream_queue 00154513",
                "6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6151 8082"),
}


CONNECTION = {
    "arm64": (20, "a9b57bfd 910003fd f9000be0 aa0203e0 910083e2",
        "f9400be0 910083e1 910063e2 libp2p_noise_out b50001c0 f9400be4 f9400fe5 91028084 8b050085 9100a3e1 f94013e3 d2800002 eb03005f 540000a0 38626826 382268a6 91000442 17fffffb",
        "a8cb7bfd d65f03c0"),
    "x86_64": (19, "4881eca8000000 48893c24 4889d7 488d542410",
        "488b3c24 488d742410 488d542408 libp2p_noise_out 4885c0 7536 4c8b0c24 4c8b442408 4981c1a0000000 4d01c1 488d742418 488b4c2410 ba00000000 4839ca 740f 4c0fb60416 45880411 4883c201 ebec",
        "4881c4a8000000 c3"),
    "riscv64": (20, "f5010113 00113023 00a13823 00060513 02010613",
        "01013503 02010593 01810613 libp2p_noise_out 02051e63 01013703 01813783 0a070713 00f707b3 02810593 02013683 00000613 00d60e63 00c588b3 0008c883 00c78833 01180023 00160613 fe9ff06f",
        "00013083 0b010113 00008067"),
}


def caller_edge(runner, target, isa, leaf, length, nm, listing):
    indices = {address: index for index, (address, _, _) in enumerate(listing)}
    expected = {}
    for name, (offset, prefix, continuation, suffix) in (
            ("libp2p_conn_out", CONNECTION[isa]),
            ("libp2p_stream_ms_out", CALLS[isa])):
        caller = linked_address(runner, target, 1, nm, name)
        start = indices[caller]
        expected[caller + offset] = name, offset, prefix, continuation, suffix
        sequence = prefix.split() + [ENTRY] + continuation.split() + suffix.split()
        for j, token in enumerate(sequence):
            address, raw, operation = listing[start + j]
            if token.startswith("libp2p_"):
                destination = linked_address(runner, target, 1, nm, token)
                encoded = bytes.fromhex(raw)
                encoded = encoded if isa == "x86_64" else encoded[::-1]
                if (operation.split()[0] not in CALL_OPS or
                        len(encoded) != (5 if isa == "x86_64" else 4) or
                        call_target(isa, address, encoded) != destination):
                    raise ValueError(f"{runner}: changed call to {token} in {name}")
            elif raw != token:
                raise ValueError(f"{runner}: changed {name} at {address - caller:#x}: {raw} != {token}")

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
        name, offset, prefix, continuation, suffix = expected.pop(address)
        edges.append({"caller": name, "offset": offset, "setup": prefix, "return": suffix,
                      "continuation": continuation})
    if expected:
        raise ValueError(f"{runner}: missing the original calls to {ENTRY}")
    return edges


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "ms-put-test.o":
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
    entry = vector_address(runner, system, nm, "_test_ms_put" if system == "macos" else "test_ms_put")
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
