#!/usr/bin/env python3
"""Check the linked mesh removal, square call and caller setup."""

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
ENTRY = "libp2p_mesh_remove"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 13, "x86_64": 14, "riscv64": 16}
CALLEES = {
    "leave": ("libp2p_score_mesh_leave", {"arm64": (12, 12080), "x86_64": (13, 13056),
                                           "riscv64": (16, 21200)}),
    "square": ("libp2p_decay", {"riscv64": (580, -11312)}),
}

PATHS = {
    "arm64": {
        "libp2p_gossip_peer_down": [
            [
                92,
                "a94307e0 f9400024 b4000344 f9400004 927f0084 b40000a4 f9400fe2 f94013e3",
                "a94307e0"
            ]
        ],
        "libp2p_rpc_sub": [
            [
                824,
                "f240013f 54000420 360800a9 aa1903e1 91004382 910e6363",
                "f94002e9"
            ]
        ],
        "libp2p_ctl_prune": [
            [
                368,
                "f90013e0 f9400004 927f0084 b40000a4 f9400be2 91008042 91002043",
                "f94013e0"
            ]
        ],
        "libp2p_mesh_maintain": [
            [
                332,
                "aa1703e0 aa1303e1 f942a762 9b020400 f942ab62 8b001840 8b000360 f942a362 d2803903 9b030821 8b010361 91004382 910e6363",
                "910006f7"
            ],
            [
                852,
                "b8777aa0 aa1303e1 f942a762 9b020400 f942ab62 8b001840 8b000360 f942a362 d2803903 9b030821 8b010361 91004382 910e6363",
                "910006f7"
            ]
        ],
        "libp2p_on_unsubscribe": [
            [
                380,
                "aa1503e0 aa1403e1 f942a762 9b020400 f942ab62 8b001840 8b000360 f942a362 d2803903 9b030821 8b010361 91004382 910e6363",
                "910006b5"
            ]
        ]
    },
    "x86_64": {
        "libp2p_gossip_peer_down": [
            [
                114,
                "488b7c2420 488b742428 488b06 4885c0 7474 488b07 4883e002 7419 488b542408 488b4c2410",
                "488b7c2420"
            ]
        ],
        "libp2p_rpc_sub": [
            [
                967,
                "f6c102 7418 4889c7 488b742410 498d5610 498d8f98030000",
                "488b0424"
            ]
        ],
        "libp2p_ctl_prune": [
            [
                404,
                "48897c2420 488b07 4883e002 7412 488b542410 4883c220 488d4a08",
                "488b7c2420"
            ]
        ],
        "libp2p_mesh_maintain": [
            [
                405,
                "488b3c24 4889de 490fafbf48050000 4801f7 48c1e706 4903bf50050000 4c01ff 4869f6c8010000 4903b740050000 4c01fe 498d5610 498d8f98030000",
                "48ff0424"
            ],
            [
                1065,
                "418b3c84 4889de 490fafbf48050000 4801f7 48c1e706 4903bf50050000 4c01ff 4869f6c8010000 4903b740050000 4c01fe 498d5610 498d8f98030000",
                "48ff0424"
            ]
        ],
        "libp2p_on_unsubscribe": [
            [
                406,
                "4c89e7 4889ee 490fafbf48050000 4801f7 48c1e706 4903bf50050000 4c01ff 4869f6c8010000 4903b740050000 4c01fe 498d5610 498d8f98030000",
                "49ffc4"
            ]
        ]
    },
    "riscv64": {
        "libp2p_gossip_peer_down": [
            [
                104,
                "02013503 02813583 0005b283 06028663 00053283 0022f293 00028c63 00813603 01013683",
                "02013503"
            ]
        ],
        "libp2p_rpc_sub": [
            [
                640,
                "06030b63 0022f313 00030963 85de 010d0613 398c8693",
                "000ab283"
            ]
        ],
        "libp2p_ctl_prune": [
            [
                360,
                "02a13023 00053703 00277713 00070a63 01013603 02060613 00860693",
                "02013503"
            ]
        ],
        "libp2p_mesh_maintain": [
            [
                238,
                "8556 85a6 548cb603 02c50533 952e 051a 550cb603 9532 9566 1c800613 02c585b3 540cb603 95b2 95e6 010d0613 398c8693",
                "0a85"
            ],
            [
                644,
                "0002e503 85a6 548cb603 02c50533 952e 051a 550cb603 9532 9566 1c800613 02c585b3 540cb603 95b2 95e6 010d0613 398c8693",
                "0a85"
            ]
        ],
        "libp2p_on_unsubscribe": [
            [
                296,
                "854e 85ca 548cb603 02c50533 952e 051a 550cb603 9532 9566 1c800613 02c585b3 540cb603 95b2 95e6 010d0613 398c8693",
                "0985"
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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "mesh-remove-test.o":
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
    entry = vector_address(runner, system, nm, "_test_mesh_remove" if system == "macos" else "test_mesh_remove")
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
        origin = start if key == "leave" else results["libp2p_score_mesh_leave"]["address"]
        site = origin + offset
        encoded = text_bytes(runner, site, 5 if isa == "x86_64" else 4, objdump)
        if callee != origin + distance or call_target(isa, site, encoded) != callee:
            raise ValueError(f"{runner}: mesh removal must call {name} at the bound address")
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
    if set(images) != set(PATHS) | {"leave-" + key for key in PATHS} | {"square-riscv64"}:
        raise ValueError("expected mesh removal and callee images for each ISA")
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
