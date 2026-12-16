#!/usr/bin/env python3
"""Check the linked heap release routine and all thirteen call sites."""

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
ENTRY = "libp2p_heap_free"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 57, "x86_64": 51, "riscv64": 54}

# Call offset, argument setup and continuation. Call targets are decoded below.
PATHS = {
    "arm64": {
        "libp2p_conn_free": [
            (48, "f903180b f9000bea 910043e1", "a8c27bfd"),
        ],
        "libp2p_conn_teardown": [
            (388, "f90033e0 aa1b03e0 910183e1", "f900427f"),
        ],
        "libp2p_stream_free": [
            (308, "f90033e0 aa1b03e0 910183e1", "f9002e76"),
            (336, "f90033e0 aa1b03e0 910183e1", "f9409260"),
            (356, "f90033e0 aa1b03e0 910183e1", "f9401269"),
        ],
        "libp2p_stream_open": [
            (268, "f90033e0 aa1b03e0 910183e1", "d2800000"),
        ],
        "libp2p_stream_reset": [
            (56, "f9002d8b f9000fe9 910063e1", "f9400be0"),
        ],
        "libp2p_chunk_take": [
            (160, "b100047f 54000041 f9003043", "a8c27bfd"),
        ],
        "libp2p_mc_drop_tail": [
            (28, "d2800000 14000010 a90107e0", "a94107e0"),
        ],
        "libp2p_gs_push": [
            (160, "d2800000 14000003 f900043f", "a8c27bfd"),
        ],
        "libp2p_gossip_rx": [
            (564, "f90033e0 aa1b03e0 910183e1", "17ffff7c"),
        ],
        "libp2p_pend_free": [
            (36, "b900053f f9000bea 910043e1", "a8c27bfd"),
        ],
        "libp2p_free_kept": [
            (40, "f903e00b f9000fe9 910063e1", "f9400be0"),
        ],
    },
    "x86_64": {
        "libp2p_conn_free": [
            (60, "48898f30060000 48890424 4889e6", "4883c408"),
        ],
        "libp2p_conn_teardown": [
            (404, "48897c2430 4c89ff 488d742430", "48c7838000000000000000"),
        ],
        "libp2p_stream_free": [
            (357, "48897c2440 4c89ff 488d742440", "4c896b58"),
            (388, "48897c2440 4c89ff 488d742440", "488bbb20010000"),
            (413, "48897c2440 4c89ff 488d742440", "488b4320"),
        ],
        "libp2p_stream_open": [
            (286, "48897c2420 4c89ff 488d742420", "31c0"),
        ],
        "libp2p_stream_reset": [
            (45, "48894158 48891424 4889e6", "488b7c2408"),
        ],
        "libp2p_chunk_take": [
            (132, "4883f8ff 7504 49894060", "4883c408"),
        ],
        "libp2p_mc_drop_tail": [
            (26, "7451 48897c2420 4889742428", "488b7c2420"),
        ],
        "libp2p_gs_push": [
            (147, "31c0 eb0d 48c7460800000000", "4883c408"),
        ],
        "libp2p_gossip_rx": [
            (720, "4889bc24c0000000 4c89ff 488db424c0000000", "e940fdffff"),
        ],
        "libp2p_pend_free": [
            (36, "c7420400000000 48890424 4889e6", "4883c408"),
        ],
        "libp2p_free_kept": [
            (40, "488987c0070000 48891424 4889e6", "488b7c2408"),
        ],
    },
    "riscv64": {
        "libp2p_conn_free": [
            (48, "62753823 00613423 00810593", "00013083"),
        ],
        "libp2p_conn_teardown": [
            (330, "f4aa 8566 10ac", "0804b023"),
        ],
        "libp2p_stream_free": [
            (210, "f4aa 8566 10ac", "0544bc23"),
            (230, "f4aa 8566 10ac", "1204b503"),
            (244, "f4aa 8566 10ac", "0204b283"),
        ],
        "libp2p_stream_open": [
            (204, "f4aa 8566 10ac", "4501"),
        ],
        "libp2p_stream_reset": [
            (56, "04763c23 00513823 01010593", "00813503"),
        ],
        "libp2p_chunk_take": [
            (152, "fff00293 00569463 06d63023", "00013083"),
        ],
        "libp2p_mc_drop_tail": [
            (32, "0480006f 00a13023 00b13423", "00013503"),
        ],
        "libp2p_gs_push": [
            (156, "00000513 00c0006f 0005b423", "00013083"),
        ],
        "libp2p_gossip_rx": [
            (396, "f4aa 8566 10ac", "bd49"),
        ],
        "libp2p_pend_free": [
            (36, "0002a223 00613423 00810593", "00013083"),
        ],
        "libp2p_free_kept": [
            (40, "7c753023 00513823 01010593", "00813503"),
        ],
    },
}


def caller_edge(runner, target, isa, leaf, length, nm, listing, objdump):
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    expected = {}
    for caller, paths in PATHS[isa].items():
        origin = linked_address(runner, target, 1, nm, caller)
        for offset, setup, after in paths:
            pc = origin + offset
            at = positions[pc]
            if [row[1] for row in listing[at-3:at]] != setup.split() or listing[at+1][1] != after:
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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "heap-free-test.o":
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
    entry = vector_address(runner, system, nm, "_test_heap_free" if system == "macos" else "test_heap_free")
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
    if set(images) != set(PATHS):
        raise ValueError("expected one heap release image per ISA")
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
        "calls": caller_edge(runner, args.target, isa, leaf, len(image), args.nm, listing, args.objdump),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
