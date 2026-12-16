#!/usr/bin/env python3
"""Check the linked stream abort, all incoming requests and the extension and subscription callees."""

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
ENTRY = "libp2p_stream_abort"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 41, "x86_64": 43, "riscv64": 41}
CALLEES = {
    "reset": ("libp2p_stream_reset", {
        "arm64": (152, 176), "x86_64": (148, 160), "riscv64": (148, 176),
    }),
}
PATHS = {
    "arm64": {
        "libp2p_stream_ms": [
            (1264, "cb1b0263 f90033e3 aa1b03e0 910183e1 9101a3e2 handle d28000a3 f9003be3 aa1b03e0 910183e1 f9400782", "a94573fb"),
        ],
        "libp2p_stream_data": [
            (580, "cb1b0263 f90033e3 aa1b03e0 910183e1 9101a3e2 handle d28000a3 f9003be3 aa1b03e0 910183e1 f9400782", "a94573fb"),
        ],
        "libp2p_gossip_rx": [
            (616, "cb1b0263 f90033e3 aa1b03e0 910183e1 9101a3e2 handle d28000a3 f9003be3 aa1b03e0 910183e1 f9400782", "a94573fb"),
        ],
        "libp2p_on_stream_write": [
            (180, "cb1b0283 f90033e3 aa1b03e0 910183e1 9101a3e2 handle d2800083 f9003be3 aa1b03e0 910183e1 f9400782", "a94573fb"),
        ],
        "libp2p_q_opened": [
            (320, "cb1b0283 f90033e3 aa1b03e0 910183e1 9101a3e2 handle d2800083 f9003be3 aa1b03e0 910183e1 f9400782", "14000007"),
        ],
    },
    "x86_64": {
        "libp2p_stream_ms": [
            (1556, "4889d8 4c29f8 4889442420 4c89ff 488d742420 488d542428 handle 48c744243005000000 4c89ff 488d742420 498b5608", "4881c4e8000000"),
        ],
        "libp2p_stream_data": [
            (601, "4889d8 4c29f8 4889442420 4c89ff 488d742420 488d542428 handle 48c744243005000000 4c89ff 488d742420 498b5608", "4881c4c8000000"),
        ],
        "libp2p_gossip_rx": [
            (780, "4889d8 4c29f8 4889442420 4c89ff 488d742420 488d542428 handle 48c744243005000000 4c89ff 488d742420 498b5608", "4881c4c8000000"),
        ],
        "libp2p_on_stream_write": [
            (180, "4889e8 4c29f8 4889442420 4c89ff 488d742420 488d542428 handle 48c744243004000000 4c89ff 488d742420 498b5608", "4883c448"),
        ],
        "libp2p_q_opened": [
            (387, "4889e8 4c29f8 4889442420 4c89ff 488d742420 488d542428 handle 48c744243004000000 4c89ff 488d742420 498b5608", "eb1e"),
        ],
    },
    "riscv64": {
        "libp2p_stream_ms": [
            (488, "419482b3 f896 8566 188c 18b0 handle 4295 e116 8566 188c 008d3603", "ac3d"),
            (1062, "419482b3 f896 8566 188c 18b0 handle 4295 e116 8566 188c 008d3603", "6082"),
        ],
        "libp2p_stream_data": [
            (378, "419482b3 f896 8566 188c 18b0 handle 4295 e116 8566 188c 008d3603", "6082"),
        ],
        "libp2p_gossip_rx": [
            (430, "419482b3 f896 8566 188c 18b0 handle 4295 e116 8566 188c 008d3603", "6082"),
        ],
        "libp2p_on_stream_write": [
            (132, "419902b3 f896 8566 188c 18b0 handle 4291 e116 8566 188c 008d3603", "6082"),
        ],
        "libp2p_q_opened": [
            (228, "419902b3 f896 8566 188c 18b0 handle 4291 e116 8566 188c 008d3603", "a811"),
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
            pattern = setup.split()
            actual = listing[at-len(pattern):at]
            pc0, code, _ = actual[pattern.index("handle")]
            encoded = bytes.fromhex(code)
            if isa != "x86_64":
                encoded = encoded[::-1]
            if call_target(isa, pc0, encoded) != linked_address(runner, target, 1, nm, "libp2p_stream_handle"):
                raise ValueError(f"{runner}: missing handle construction at {caller}+{offset}")
            pattern[pattern.index("handle")] = code
            if [row[1] for row in actual] != pattern or listing[at+1][1] != after:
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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "stream-abort-test.o":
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
    entry = vector_address(runner, system, nm, "_test_stream_abort" if system == "macos" else "test_stream_abort")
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
        if callee != start + distance or call_target(isa, site, encoded) != callee:
            raise ValueError(f"{runner}: stream abort must call {name} at the bound address")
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
        raise ValueError("expected stream abort and callee images for each ISA")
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
