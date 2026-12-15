#!/usr/bin/env python3
"""Check the linked connection writer, its two callees and all negotiation call sites."""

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
ENTRY = "libp2p_conn_out"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 26, "x86_64": 26, "riscv64": 28}
literal_address = runpy.run_path(str(ROOT / "verification/ms-is/check-linked.py"))["literal_address"]
# Call offset, three preceding instructions, first instruction after the call, slice length.
PATHS = {
    "arm64": {
        "libp2p_on_connected": [
            (132, "aa1303e0 10ff90e1 10ffa402", "aa1303e0", 19),
            (148, "aa1303e0 10ff9161 10ffa402", "a94573fb", 7),
        ],
        "libp2p_conn_propose_muxer": [
            (72, "aa1303e0 10ff4a41 10ff5d62", "f9400669", 19),
            (104, "9a811141 aa1303e0 10ff5d62", "a94573fb", 13),
        ],
        "libp2p_conn_ms": [
            (120, "aa1303e0 10ff4441 10ff5762", "1400007a", 19),
            (192, "aa1303e0 10ff4301 10ff55a2", "14000026", 7),
            (328, "aa1303e0 aa1703e1 10ff51e2", "f902767f", 13),
            (588, "aa1303e0 10ff3761 10ff49c2", "14000005", 13),
            (608, "aa1303e0 10ff35c1 10ff49a2", "f902767f", 3),
        ],
    },
    "x86_64": {
        "libp2p_on_connected": [
            (110, "4889df 488d35a1f1ffff 488d1512f4ffff", "4889df", 19),
            (132, "4889df 488d35abf1ffff 488d150cf4ffff", "4883c438", 7),
        ],
        "libp2p_conn_propose_muxer": [
            (65, "4889df 488d353ee9ffff 488d15afebffff", "488d3553e9ffff", 19),
            (106, "480f45f1 4889df 488d15a6ebffff", "4883c428", 13),
        ],
        "libp2p_conn_ms": [
            (132, "4889df 488d357be8ffff 488d15eceaffff", "e982020000", 19),
            (230, "4889df 488d3539e8ffff 488d159aeaffff", "e9d0000000", 7),
            (419, "4889df 488b3424 488d15ede9ffff", "48c783e804000000000000", 13),
            (755, "4889df 488d3544e6ffff 488d159de8ffff", "eb16", 13),
            (779, "4889df 488d350ce6ffff 488d1595e8ffff", "48c783e804000000000000", 3),
        ],
    },
    "riscv64": {
        "libp2p_on_connected": [
            (110, "57a58593 fffff617 72a60613", "8526", 19),
            (132, "58458593 fffff617 72460613", "6082", 7),
        ],
        "libp2p_conn_propose_muxer": [
            (76, "ebc58593 fffff617 06c60613", "0084b283", 19),
            (118, "8526 fffff617 06260613", "6082", 13),
        ],
        "libp2p_conn_ms": [
            (118, "df258593 fffff617 fa260613", "aa65", 19),
            (186, "dce58593 fffff617 f6e60613", "a069", 7),
            (312, "85d6 fffff617 f0060613", "4e04b423", 13),
            (534, "c8a58593 fffff617 e2260613", "a821", 13),
            (558, "c5258593 fffff617 e1a60613", "4e04b423", 3),
        ],
    },
}

# Model keys, symbol names and each ordered (call offset, backward distance).
CALLEES = {
    "ms": ("libp2p_ms_put", {"arm64": (20, 1568), "x86_64": (19, 1648), "riscv64": (20, 1168)}),
    "noise": ("libp2p_noise_out", {"arm64": (36, 14656), "x86_64": (38, 15328), "riscv64": (36, 9648)}),
}


def caller_edge(runner, target, isa, leaf, length, nm, listing, objdump):
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    expected = {}
    for caller, paths in PATHS[isa].items():
        origin = linked_address(runner, target, 1, nm, caller)
        for offset, setup, after, size in paths:
            pc = origin + offset
            at = positions[pc]
            if [row[1] for row in listing[at-3:at]] != setup.split() or listing[at+1][1] != after:
                raise ValueError(f"{runner}: changed argument or continuation at {caller}+{offset}")
            reg = {"arm64": 2, "x86_64": 2, "riscv64": 12}[isa]
            back = 2 if isa == "riscv64" else 1
            ptr = literal_address(isa, listing[at-back:at], reg)
            if ptr % 8 or text_bytes(runner, ptr, 16, objdump) != size.to_bytes(16, "little"):
                raise ValueError(f"{runner}: bad length or offset at {caller}+{offset}")
            expected[pc] = dict(caller=caller, offset=offset, slice=ptr, length=size)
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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "conn-out-test.o":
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
    entry = vector_address(runner, system, nm, "_test_conn_out" if system == "macos" else "test_conn_out")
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
            raise ValueError(f"{runner}: connection writer must call {name} at the bound address")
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
        raise ValueError("expected writer, encoder and reservation images for each ISA")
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
