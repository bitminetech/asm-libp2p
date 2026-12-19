#!/usr/bin/env python3
"""Check the linked Peer departure, its full call tree and caller setup."""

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
ENTRY = "libp2p_peer_down"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 61, "x86_64": 69, "riscv64": 75}
CALLEES = {
    "gossip": ("libp2p_gossip_peer_down", {"arm64": (24, -34160), "x86_64": (31, -36992), "riscv64": (32, -38896)}),
    "action": ("libp2p_action", {"arm64": (48, -88544), "x86_64": (61, -92816), "riscv64": (60, -79920)}),
    "copy": ("libp2p_copy", {"arm64": (128, -90320), "x86_64": (176, -94480), "riscv64": (160, -81344)}),
    "release": ("libp2p_peer_release", {"arm64": (228, -57824), "x86_64": (311, -61152), "riscv64": (280, -57904)}),
    "drop": ("libp2p_promise_drop_peer", {"arm64": (48, -4176), "x86_64": (58, -4112),
                                          "riscv64": (56, -3184)}),
    "remove": ("libp2p_mesh_remove", {"arm64": (92, 7904), "x86_64": (114, 8896),
                                     "riscv64": (104, 5760)}),
    "leave": ("libp2p_score_mesh_leave", {"arm64": (12, 12080), "x86_64": (13, 13056),
                                           "riscv64": (16, 21200)}),
    "square": ("libp2p_decay", {"riscv64": (580, -11312)}),
}

PATHS = {
    "arm64": {
        "libp2p_conn_teardown": [
            [
                652,
                "14000036 f9400be0 f94013e3 f90027e3 f942a403 f9002be3 f94023e4 9b047c63 d37ae463 f942a804 8b040063 f9002fe3 f942a004 f90033e4 f9401fe4 cb000084 f90037e4 910103e1 f9400fe2",
                "14000022"
            ]
        ]
    },
    "x86_64": {
        "libp2p_conn_teardown": [
            [
                805,
                "e9f2000000 488b7c2410 488b4c2420 48894c2448 488b8f48050000 48894c2450 4c8b442440 490fafc8 48c1e106 4c8b8750050000 4c01c1 48894c2458 4c8b8740050000 4c89442460 4c8b442438 4929f8 4c89442468 488d742440 488b542418",
                "e98e000000"
            ]
        ]
    },
    "riscv64": {
        "libp2p_conn_teardown": [
            [
                648,
                "0cc0006f 01013503 02013683 04d13423 54853683 04d13823 04013703 02e686b3 00669693 55053703 00e686b3 04d13c23 54053703 06e13023 03813703 40a70733 06e13423 04010593 01813603",
                "07c0006f"
            ]
        ]
    }
}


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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "peer-down-test.o":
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
    entry = vector_address(runner, system, nm, "_test_peer_down" if system == "macos" else "test_peer_down")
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
        if isa not in axes:
            continue
        model = bytes(models[key + "-" + isa])
        callee = resolve(name, len(model))
        offset, distance = axes[isa]
        parent = {"drop": "libp2p_gossip_peer_down", "remove": "libp2p_gossip_peer_down",
                  "leave": "libp2p_mesh_remove", "square": "libp2p_score_mesh_leave"}.get(key)
        origin = results[parent]["address"] if parent else start
        site = origin + offset
        encoded = text_bytes(runner, site, 5 if isa == "x86_64" else 4, objdump)
        if callee != origin + distance or call_target(isa, site, encoded) != callee:
            raise ValueError(f"{runner}: peer departure must call {name} at the bound address")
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
    if set(images) != set(PATHS) | {child + "-" + key for key in PATHS for child in ("gossip", "action", "copy", "release", "drop", "remove", "leave")} | {"square-riscv64"}:
        raise ValueError("expected peer departure and callee images for each ISA")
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
