#!/usr/bin/env python3
"""Check the linked gossip queueing, heap release and all seven callers."""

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
ENTRY = "libp2p_gs_push"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 43, "x86_64": 41, "riscv64": 43}

# Argument conversion, call site and receipt reload in each RPC producer.
PATHS = {
    "arm64": {
        "libp2p_gs_send_sub": [(332, "aa1303e0 aa1703e1 cb1b0000 a90603e1 aa1b03e0 910183e1", "f94037e0")],
        "libp2p_gs_send_ext": [(144, "aa1303e0 aa1403e1 cb1b0000 a90603e1 aa1b03e0 910183e1", "f94037e0")],
        "libp2p_gs_send_partial": [(732, "aa1303e0 aa1703e1 cb1b0000 a90603e1 aa1b03e0 910183e1", "f94037e0")],
        "libp2p_gs_send_msg": [(392, "aa1303e0 aa1803e1 cb1b0000 a90603e1 aa1b03e0 910183e1", "f94037e0")],
        "libp2p_gs_send_graft": [(392, "aa1303e0 aa1603e1 cb1b0000 a90603e1 aa1b03e0 910183e1", "f94037e0")],
        "libp2p_gs_send_prune": [(512, "aa1303e0 aa1603e1 cb1b0000 a90603e1 aa1b03e0 910183e1", "f94037e0")],
        "libp2p_gs_send_ids": [(632, "aa1303e0 aa1a03e1 cb1b0000 a90603e1 aa1b03e0 910183e1", "f94037e0")],
    },
    "x86_64": {
        "libp2p_gs_send_sub": [(350, "4889df 488b3424 4c29ff 4889742420 48897c2428 4c89ff 488d742420", "488b442428")],
        "libp2p_gs_send_ext": [(111, "4889df 4889d6 4c29ff 4889742420 48897c2428 4c89ff 488d742420", "488b442428")],
        "libp2p_gs_send_partial": [(850, "4889df 488b3424 4c29ff 4889742420 48897c2428 4c89ff 488d742420", "488b442428")],
        "libp2p_gs_send_msg": [(437, "4889df 488b742408 4c29ff 4889742420 48897c2428 4c89ff 488d742420", "488b442428")],
        "libp2p_gs_send_graft": [(444, "4889df 4c89ee 4c29ff 4889742420 48897c2428 4c89ff 488d742420", "488b442428")],
        "libp2p_gs_send_prune": [(585, "4889df 4c89ee 4c29ff 4889742420 48897c2428 4c89ff 488d742420", "488b442428")],
        "libp2p_gs_send_ids": [(733, "4889df 488b742418 4c29ff 4889742420 48897c2428 4c89ff 488d742420", "488b442428")],
    },
    "riscv64": {
        "libp2p_gs_send_sub": [(262, "8526 85d6 41950533 f8ae fcaa 8566 188c", "7566")],
        "libp2p_gs_send_ext": [(110, "8526 85ca 41950533 f8ae fcaa 8566 188c", "7566")],
        "libp2p_gs_send_partial": [(514, "8526 85d6 41950533 f8ae fcaa 8566 188c", "7566")],
        "libp2p_gs_send_msg": [(264, "8526 85da 41950533 f8ae fcaa 8566 188c", "7566")],
        "libp2p_gs_send_graft": [(272, "8526 85d2 41950533 f8ae fcaa 8566 188c", "7566")],
        "libp2p_gs_send_prune": [(354, "8526 85d2 41950533 f8ae fcaa 8566 188c", "7566")],
        "libp2p_gs_send_ids": [(434, "8526 85e2 41950533 f8ae fcaa 8566 188c", "7566")],
    },
}


CALLEES = {"heap": ("libp2p_heap_free", {"arm64": (160, 51552), "x86_64": (147, 53008), "riscv64": (156, 38880)})}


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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "gs-push-test.o":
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
    entry = vector_address(runner, system, nm, "_test_gs_push" if system == "macos" else "test_gs_push")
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
            raise ValueError(f"{runner}: gossip queueing must call {name} at the bound address")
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
        raise ValueError("expected gossip queueing and heap release images for each ISA")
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
