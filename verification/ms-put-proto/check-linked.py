#!/usr/bin/env python3
"""Bind the reviewed leaf and the multistream protocol caller path to the linked images."""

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
ENTRY = "libp2p_ms_put_proto"
BRANCH = re.compile(r"^(callq?|bl|jal|j|jmpq?|b) (?:ra, )?(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 25, "x86_64": 25, "riscv64": 27}

# Exact stream frame, slice setup, queue arguments and return.
# Relocatable calls are checked against the actual linked symbol addresses.
CALLS = {
    "arm64": (44,
        "a9b47bfd 910003fd f9400023 a9010fe0 f9400421 8b010001 f9400023 a9027fe3 91002021 910083e0 9100c3e2",
        "a9410fe0 f9401be4 a90213ff f9001be3 910083e1 9100e3e2 libp2p_stream_queue",
        "a8cc7bfd d65f03c0"),
    "x86_64": (58,
        "4881ecd8000000 488b06 48897c2420 4889442428 488b7608 4801fe 488b06 4889442430 48c744243800000000 4883c608 488d7c2430 488d542440",
        "488b7c2420 488b442428 488b4c2440 48c744243000000000 48894c2438 4889442440 488d742430 488d542448 libp2p_stream_queue",
        "4881c4d8000000 c3"),
    "riscv64": (52,
        "f4010113 00113423 0005b283 00a13823 00513c23 0085b583 00b505b3 0005b283 02513023 02013423 00858593 02010513 03010613",
        "01013503 01813283 03013303 02013023 02613423 02513823 02010593 03810613 libp2p_stream_queue",
        "00813083 0c010113 00008067"),
}


def caller_edge(runner, target, isa, leaf, length, nm, listing):
    indices = {address: index for index, (address, _, _) in enumerate(listing)}
    offset, prefix, stream, suffix = CALLS[isa]
    expected = {}
    name = "libp2p_stream_ms_proto"
    caller = linked_address(runner, target, 1, nm, name)
    start = indices[caller]
    expected[caller + offset] = name
    sequence = prefix.split() + [ENTRY] + stream.split() + suffix.split()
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
        name = expected.pop(address)
        edges.append({"caller": name, "offset": offset, "setup": prefix, "return": suffix,
                      "continuation": stream})
    if expected:
        raise ValueError(f"{runner}: missing the original calls to {ENTRY}")
    return edges


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "ms-put-proto-test.o":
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
    entry = vector_address(runner, system, nm, "_test_ms_put_proto" if system == "macos" else "test_ms_put_proto")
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
