#!/usr/bin/env python3
"""Check the linked pruning helper, all incoming requests and the conversion and PRUNE callees."""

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
ENTRY = "libp2p_prune_to"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 35, "x86_64": 32, "riscv64": 43}
CALLEES = {
    "convert": ("libp2p_backoff_secs", {
        "arm64": (116, -64), "x86_64": (122, -64), "riscv64": (144, -64),
    }),
    "send": ("libp2p_gs_send_prune", {
        "arm64": (128, -6832), "x86_64": (136, -7584), "riscv64": (156, -4976),
    }),
}

PATHS = {
    "arm64": {
        "libp2p_ctl_graft": [
            [
                580,
                "aa1503e1 f941a362 a90607e0 f9400b89 a9070be9 aa1b03e0 910183e1",
                "a94573fb"
            ]
        ],
        "libp2p_mesh_maintain": [
            [
                276,
                "aa1303e1 f941a362 a90607e0 f9400b89 a9070be9 aa1b03e0 910183e1",
                "aa1703e0"
            ],
            [
                556,
                "aa1303e1 f941a362 a90607e0 f9400b89 a9070be9 aa1b03e0 910183e1",
                "b8777aa0"
            ]
        ],
        "libp2p_on_unsubscribe": [
            [
                324,
                "aa1403e1 f941a762 a90607e0 f9400b89 a9070be9 aa1b03e0 910183e1",
                "aa1503e0"
            ]
        ]
    },
    "x86_64": {
        "libp2p_ctl_graft": [
            [
                703,
                "4c89e6 498b9740030000 48897c2420 4889742428 498b4610 4889442430 4889542438 4c89ff 488d742420",
                "4881c498010000"
            ]
        ],
        "libp2p_mesh_maintain": [
            [
                340,
                "4889de 498b9740030000 48897c2420 4889742428 498b4610 4889442430 4889542438 4c89ff 488d742420",
                "488b3c24"
            ],
            [
                683,
                "4889de 498b9740030000 48897c2420 4889742428 498b4610 4889442430 4889542438 4c89ff 488d742420",
                "488b0424"
            ]
        ],
        "libp2p_on_unsubscribe": [
            [
                342,
                "4889ee 498b9748030000 48897c2420 4889742428 498b4610 4889442430 4889542438 4c89ff 488d742420",
                "4c89e7"
            ]
        ]
    },
    "riscv64": {
        "libp2p_ctl_graft": [
            [
                442,
                "85ce 340cb603 f8aa fcae 010d3283 e116 e532 8566 188c",
                "6082"
            ]
        ],
        "libp2p_mesh_maintain": [
            [
                186,
                "85a6 340cb603 f8aa fcae 010d3283 e116 e532 8566 188c",
                "8556"
            ],
            [
                404,
                "85a6 340cb603 f8aa fcae 010d3283 e116 e532 8566 188c",
                "002a9293"
            ]
        ],
        "libp2p_on_unsubscribe": [
            [
                242,
                "85ca 348cb603 f8aa fcae 010d3283 e116 e532 8566 188c",
                "854e"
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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "prune-to-test.o":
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
    entry = vector_address(runner, system, nm, "_test_prune_to" if system == "macos" else "test_prune_to")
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
            raise ValueError(f"{runner}: pruning helper must call {name} at the bound address")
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
        raise ValueError("expected pruning helper and callee images for each ISA")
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
