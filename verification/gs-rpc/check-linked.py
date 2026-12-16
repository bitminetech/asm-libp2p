#!/usr/bin/env python3
"""Check the linked RPC header generation, heap allocation and all seven callers."""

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
ENTRY = "libp2p_gs_rpc"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 52, "x86_64": 57, "riscv64": 52}

# Each caller passes the state and a stack request, then loads the returned chunk.
PATHS = {
    "arm64": {
        "libp2p_gs_send_sub": [(160, "aa1603e2 d2800023 a9070fe2 aa1b03e0 910183e1", "f94033e1")],
        "libp2p_gs_send_ext": [(64, "d2800082 d2800063 a9070fe2 aa1b03e0 910183e1", "f94033e1")],
        "libp2p_gs_send_partial": [(376, "aa1603e2 d2800143 a9070fe2 aa1b03e0 910183e1", "f94033e1")],
        "libp2p_gs_send_msg": [(200, "aa1703e2 d2800043 a9070fe2 aa1b03e0 910183e1", "f94033e1")],
        "libp2p_gs_send_graft": [(184, "aa1303e0 d2800063 a9070fe2 aa1b03e0 910183e1", "f94033e1")],
        "libp2p_gs_send_prune": [(220, "aa1303e0 d2800063 a9070fe2 aa1b03e0 910183e1", "f94033e1")],
        "libp2p_gs_send_ids": [(308, "aa1303e0 d2800063 a9070fe2 aa1b03e0 910183e1", "f94033e1")],
    },
    "x86_64": {
        "libp2p_gs_send_sub": [(163, "4889df b901000000 4889542430 48894c2438 4c89ff 488d742420", "488b542420")],
        "libp2p_gs_send_ext": [(55, "ba04000000 b903000000 4889542430 48894c2438 4c89ff 488d742420", "488b542420")],
        "libp2p_gs_send_partial": [(413, "4c89ea b90a000000 4889542430 48894c2438 4c89ff 488d742420", "488b542420")],
        "libp2p_gs_send_msg": [(202, "4889df b902000000 4889542430 48894c2438 4c89ff 488d742420", "488b542420")],
        "libp2p_gs_send_graft": [(218, "4889df b903000000 4889542430 48894c2438 4c89ff 488d742420", "488b542420")],
        "libp2p_gs_send_prune": [(281, "4889df b903000000 4889542430 48894c2438 4c89ff 488d742420", "488b542420")],
        "libp2p_gs_send_ids": [(342, "4889df b903000000 4889542430 48894c2438 4c89ff 488d742420", "488b542420")],
    },
    "riscv64": {
        "libp2p_gs_send_sub": [(126, "8652 4685 e132 e536 8566 188c", "75c6")],
        "libp2p_gs_send_ext": [(52, "4611 468d e132 e536 8566 188c", "75c6")],
        "libp2p_gs_send_partial": [(264, "8652 46a9 e132 e536 8566 188c", "75c6")],
        "libp2p_gs_send_msg": [(134, "8656 4689 e132 e536 8566 188c", "75c6")],
        "libp2p_gs_send_graft": [(126, "8526 468d e132 e536 8566 188c", "75c6")],
        "libp2p_gs_send_prune": [(146, "8526 468d e132 e536 8566 188c", "75c6")],
        "libp2p_gs_send_ids": [(206, "8526 468d e132 e536 8566 188c", "75c6")],
    },
}


CALLEES = {"heap": ("libp2p_gs_alloc", {"arm64": (60, 1744), "x86_64": (61, 2368), "riscv64": (60, 1376)})}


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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "gs-rpc-test.o":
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
    entry = vector_address(runner, system, nm, "_test_gs_rpc" if system == "macos" else "test_gs_rpc")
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
            raise ValueError(f"{runner}: RPC header generation must call {name} at the bound address")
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
        raise ValueError("expected RPC header generation and heap allocation images for each ISA")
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
