#!/usr/bin/env python3
"""Check the linked stream reset, heap release and both reset callers."""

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
ENTRY = "libp2p_stream_reset"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 29, "x86_64": 25, "riscv64": 28}

# Call offset, argument setup and continuation. Call targets are decoded below.
PATHS = {
    "arm64": {
        "libp2p_stream_free": [
            (16, "a9be7bfd 910003fd f9000be0 f9000fe1", "f9400be0"),
        ],
        "libp2p_stream_abort": [
            (152, "a9bf7bfd 910003fd f9400023 8b030003 f9400c64 f9401065 f9400046 f9400447 f9400848 8b0800e7 cb0700c6 8b070047 f1000cbf 54000101 36380304 f10060df 540002c3 f9400429 d280030a d28001eb 1400000d b5000225 36000204 f940b065 f1000cbf 540001a1 f10080df 54000163 f9401869 f940082c f9000cec d280040a d280018b 8b0a0108 f9000848 f90000ea f90004eb f90008e9", "a8c17bfd"),
        ],
        "libp2p_on_stream_reset": [
            (96, "f9000be5 910043e1", "d2800000"),
        ],
    },
    "x86_64": {
        "libp2p_stream_free": [
            (13, "4883ec18 48893c24 4889742408", "488b3c24"),
        ],
        "libp2p_stream_abort": [
            (148, "4883ec08 488b0e 4801f9 488b4118 4c8b5920 4c8b02 4c8b4a08 4c8b5210 4d01d1 4d29c8 4901d1 4983fb03 751f 48a980000000 7460 4983f818 725a 488b4e08 b818000000 41bb0f000000 eb37 4d85db 7544 48a901000000 743c 4c8b9960010000 4983fb03 752f 4983f820 7229 488b4610 488b4930 49894118 b820000000 41bb0c000000 4901c2 4c895210 498901 4d895908 49894910", "4883c408"),
        ],
        "libp2p_on_stream_reset": [
            (82, "4c890c24 4889e6", "31c0"),
        ],
    },
    "riscv64": {
        "libp2p_stream_free": [
            (16, "fe010113 00113023 00a13423 00b13823", "00813503"),
        ],
        "libp2p_stream_abort": [
            (148, "ff010113 00113023 0005b683 00d506b3 0186b703 0206b783 00063803 00863883 01063283 005888b3 41180833 011608b3 00300313 02679063 08077393 04038c63 01800313 04686863 0085b383 00f00e13 0300006f 04079063 00177393 02038c63 1606b783 02679863 02000313 02686463 0306b383 0105be03 01c8bc23 00c00e13 006282b3 00563823 0068b023 01c8b423 0078b823", "00013083"),
        ],
        "libp2p_on_stream_reset": [
            (90, "e43e 002c", "4501"),
        ],
    },
}


CALLEES = {"heap": ("libp2p_heap_free", {'arm64': (56, 35472), 'x86_64': (45, 36400), 'riscv64': (56, 25744)})}


def caller_edge(runner, target, isa, leaf, length, nm, listing, objdump):
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    expected = {}
    for caller, paths in PATHS[isa].items():
        origin = linked_address(runner, target, 1, nm, caller)
        for offset, setup, after in paths:
            pc = origin + offset
            at = positions[pc]
            if [row[1] for row in listing[at-len(setup.split()):at]] != setup.split() or listing[at+1][1] != after:
                raise ValueError(f"{runner}: changed argument or continuation at {caller}+{offset}")
            expected[pc] = dict(caller=caller, offset=offset)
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
        edges.append(expected.pop(address))
    if expected:
        raise ValueError(f"{runner}: missing the original calls to {ENTRY}")
    return edges


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "stream-reset-test.o":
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
    entry = vector_address(runner, system, nm, "_test_stream_reset" if system == "macos" else "test_stream_reset")
    if text_bytes(runner, leaf, len(model), objdump) != model:
        raise ValueError(f"{runner}: vector executable has different {ENTRY} bytes")
    instructions = disassembly(runner, objdump, isa, f"--start-address={entry:#x}",
                               f"--stop-address={entry + 8:#x}")
    branch = BRANCH.match(instructions[0][2]) if instructions and instructions[0][0] == entry else None
    if not branch or branch[1] not in {"b", "j", "jmp", "jmpq"} or int(branch[2], 16) != leaf:
        raise ValueError(f"{runner}: direct test must tail-branch to {ENTRY}")


def check_callees(runner, isa, start, resolve, objdump, models):
    results = {}
    for key, (name, axes) in CALLEES.items():
        model = bytes(models[key + "-" + isa])
        callee = resolve(name, len(model))
        offset, distance = axes[isa]
        site = start + offset
        encoded = text_bytes(runner, site, 5 if isa == "x86_64" else 4, objdump)
        if callee != start - distance or call_target(isa, site, encoded) != callee:
            raise ValueError(f"{runner}: stream reset release must call {name} at the bound address")
        if text_bytes(runner, callee, len(model), objdump) != model:
            raise ValueError(f"{runner}: {name} image mismatch")
        results[name] = dict(address=callee, call=site, image_sha256=hashlib.sha256(model).hexdigest())
    return results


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
    if set(images) != set(PATHS) | {key + "-" + axis for key in CALLEES for axis in PATHS}:
        raise ValueError("expected stream reset and heap release images for each ISA")
    image = bytes(images[isa])
    leaf = linked_address(runner, args.target, len(image), args.nm, ENTRY)
    if text_bytes(runner, leaf, len(image), args.objdump) != image:
        raise ValueError(f"{runner}: linked bytes disagree with {ENTRY}'s reviewed image")
    check_vector_entry(args.vectors_runner, system, isa, image, args.nm, args.objdump)
    callee = check_callees(runner, isa, leaf,
        lambda name, size: linked_address(runner, args.target, size, args.nm, name), args.objdump, images)
    vector = args.vectors_runner
    vector_callee = check_callees(vector, isa, vector_address(vector, system, args.nm, ENTRY),
        lambda name, size: vector_address(vector, system, args.nm, name), args.objdump, images)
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
        "callee": callee, "vector_callee": vector_callee,
        "calls": caller_edge(runner, args.target, isa, leaf, len(image), args.nm, listing, args.objdump),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
