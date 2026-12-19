#!/usr/bin/env python3
"""Check the linked OnUnsubscribe, its full call tree and caller setup."""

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
relocation = runpy.run_path(str(ROOT / "verification/mplex-header/check-linked.py"))
call_target = relocation["call_target"]
ENTRY = "libp2p_on_unsubscribe"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 101, "x86_64": 97, "riscv64": 111}
CALLEES = {
    "arm64": [
        [
            "libp2p_on_unsubscribe",
            "prune_to",
            "libp2p_prune_to",
            268,
            -30160
        ],
        [
            "libp2p_on_unsubscribe",
            "mesh_remove",
            "libp2p_mesh_remove",
            292,
            -27184
        ],
        [
            "libp2p_on_unsubscribe",
            "gs_announce",
            "libp2p_gs_announce",
            348,
            -34384
        ],
        [
            "libp2p_prune_to",
            "backoff_secs",
            "libp2p_backoff_secs",
            116,
            -64
        ],
        [
            "libp2p_prune_to",
            "gs_send_prune",
            "libp2p_gs_send_prune",
            128,
            -6832
        ],
        [
            "libp2p_mesh_remove",
            "score_mesh_leave",
            "libp2p_score_mesh_leave",
            12,
            12080
        ],
        [
            "libp2p_gs_announce",
            "gs_ready",
            "libp2p_gs_ready",
            92,
            -8848
        ],
        [
            "libp2p_gs_announce",
            "gs_send_sub",
            "libp2p_gs_send_sub",
            112,
            -4016
        ],
        [
            "libp2p_gs_send_prune",
            "gs_rpc",
            "libp2p_gs_rpc",
            100,
            50080
        ],
        [
            "libp2p_gs_send_prune",
            "gs_push",
            "libp2p_gs_push",
            344,
            -1840
        ],
        [
            "libp2p_gs_send_sub",
            "gs_rpc",
            "libp2p_gs_rpc",
            100,
            51488
        ],
        [
            "libp2p_gs_send_sub",
            "gs_push",
            "libp2p_gs_push",
            348,
            -432
        ],
        [
            "libp2p_gs_rpc",
            "gs_alloc",
            "libp2p_gs_alloc",
            60,
            -1744
        ],
        [
            "libp2p_gs_push",
            "heap_free",
            "libp2p_heap_free",
            160,
            -51552
        ]
    ],
    "x86_64": [
        [
            "libp2p_on_unsubscribe",
            "prune_to",
            "libp2p_prune_to",
            286,
            -32384
        ],
        [
            "libp2p_on_unsubscribe",
            "mesh_remove",
            "libp2p_mesh_remove",
            318,
            -29072
        ],
        [
            "libp2p_on_unsubscribe",
            "gs_announce",
            "libp2p_gs_announce",
            390,
            -37248
        ],
        [
            "libp2p_prune_to",
            "backoff_secs",
            "libp2p_backoff_secs",
            122,
            -64
        ],
        [
            "libp2p_prune_to",
            "gs_send_prune",
            "libp2p_gs_send_prune",
            136,
            -7584
        ],
        [
            "libp2p_mesh_remove",
            "score_mesh_leave",
            "libp2p_score_mesh_leave",
            13,
            13056
        ],
        [
            "libp2p_gs_announce",
            "gs_ready",
            "libp2p_gs_ready",
            99,
            -8800
        ],
        [
            "libp2p_gs_announce",
            "gs_send_sub",
            "libp2p_gs_send_sub",
            123,
            -4112
        ],
        [
            "libp2p_gs_send_prune",
            "gs_rpc",
            "libp2p_gs_rpc",
            102,
            55328
        ],
        [
            "libp2p_gs_send_prune",
            "gs_push",
            "libp2p_gs_push",
            329,
            -1760
        ],
        [
            "libp2p_gs_send_sub",
            "gs_rpc",
            "libp2p_gs_rpc",
            98,
            56720
        ],
        [
            "libp2p_gs_send_sub",
            "gs_push",
            "libp2p_gs_push",
            322,
            -368
        ],
        [
            "libp2p_gs_rpc",
            "gs_alloc",
            "libp2p_gs_alloc",
            61,
            -2368
        ],
        [
            "libp2p_gs_push",
            "heap_free",
            "libp2p_heap_free",
            147,
            -53008
        ]
    ],
    "riscv64": [
        [
            "libp2p_on_unsubscribe",
            "prune_to",
            "libp2p_prune_to",
            260,
            -24112
        ],
        [
            "libp2p_on_unsubscribe",
            "mesh_remove",
            "libp2p_mesh_remove",
            328,
            -21904
        ],
        [
            "libp2p_on_unsubscribe",
            "gs_announce",
            "libp2p_gs_announce",
            384,
            -27104
        ],
        [
            "libp2p_prune_to",
            "backoff_secs",
            "libp2p_backoff_secs",
            144,
            -64
        ],
        [
            "libp2p_prune_to",
            "gs_send_prune",
            "libp2p_gs_send_prune",
            156,
            -4976
        ],
        [
            "libp2p_mesh_remove",
            "score_mesh_leave",
            "libp2p_score_mesh_leave",
            16,
            21200
        ],
        [
            "libp2p_gs_announce",
            "gs_ready",
            "libp2p_gs_ready",
            92,
            -6880
        ],
        [
            "libp2p_gs_announce",
            "gs_send_sub",
            "libp2p_gs_send_sub",
            112,
            -3072
        ],
        [
            "libp2p_gs_send_prune",
            "gs_rpc",
            "libp2p_gs_rpc",
            100,
            38784
        ],
        [
            "libp2p_gs_send_prune",
            "gs_push",
            "libp2p_gs_push",
            340,
            -1440
        ],
        [
            "libp2p_score_mesh_leave",
            "decay",
            "libp2p_decay",
            580,
            -11312
        ],
        [
            "libp2p_gs_send_sub",
            "gs_rpc",
            "libp2p_gs_rpc",
            100,
            39872
        ],
        [
            "libp2p_gs_send_sub",
            "gs_push",
            "libp2p_gs_push",
            344,
            -352
        ],
        [
            "libp2p_gs_rpc",
            "gs_alloc",
            "libp2p_gs_alloc",
            60,
            -1376
        ],
        [
            "libp2p_gs_push",
            "heap_free",
            "libp2p_heap_free",
            156,
            -38880
        ]
    ]
}
PATHS = {
    "arm64": {
        "libp2p_event": [
            [
                1080,
                "91004382",
                "17ffff76"
            ]
        ]
    },
    "x86_64": {
        "libp2p_event": [
            [
                1086,
                "498d5610",
                "e97afdffff"
            ]
        ]
    },
    "riscv64": {
        "libp2p_event": [
            [
                872,
                "010d0613",
                "b535"
            ]
        ]
    }
}
DISPATCH = {
    "arm64": [
        348,
        [
            "f100393f",
            "54000061",
            "aa1b03e1",
            "140000b3"
        ],
        1076
    ],
    "x86_64": [
        283,
        [
            "4883f80e",
            "750a",
            "4c89fe",
            "e911030000"
        ],
        1082
    ],
    "riscv64": [
        264,
        [
            "4339",
            "00659563",
            "85e6",
            "2540006f"
        ],
        868
    ]
}


def caller_edge(runner, target, isa, leaf, length, nm, listing, objdump):
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    expected = {}
    for caller, paths in PATHS[isa].items():
        origin = linked_address(runner, target, 1, nm, caller)
        start, sequence, dest = DISPATCH[isa]
        index = positions[origin + start]
        block = listing[index:index+len(sequence)]
        branch = BRANCH.match(block[-1][2])
        if [row[1] for row in block] != sequence or not branch or int(branch[2], 16) != origin + dest:
            raise ValueError(f"{runner}: invalid event dispatch or state argument")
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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "on-unsubscribe-test.o":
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
    entry = vector_address(runner, system, nm, "_test_on_unsubscribe" if system == "macos" else "test_on_unsubscribe")
    if text_bytes(runner, leaf, len(model), objdump) != model:
        raise ValueError(f"{runner}: vector executable has different {ENTRY} bytes")
    instructions = disassembly(runner, objdump, isa, f"--start-address={entry:#x}",
                               f"--stop-address={entry + 8:#x}")
    branch = BRANCH.match(instructions[0][2]) if instructions and instructions[0][0] == entry else None
    if not branch or branch[1] not in {"b", "j", "jmp", "jmpq"} or int(branch[2], 16) != leaf:
        raise ValueError(f"{runner}: direct test must tail-branch to {ENTRY}")


def check_callees(args, model, runner, vector):
    system, isa = args.target.split("-", 1)

    def address(symbol, length):
        if vector:
            return vector_address(runner, system, args.nm, symbol)
        return linked_address(runner, args.target, length, args.nm, symbol)

    origins = {ENTRY: address(ENTRY, len(model["unsubscribe"]))}
    results = {}
    for parent, key, name, offset, distance in CALLEES[isa]:
        image = bytes(model[key])
        child = address(name, len(image))
        site = origins[parent] + offset
        call = text_bytes(runner, site, 5 if isa == "x86_64" else 4, args.objdump)
        if child != origins[parent] + distance or call_target(isa, site, call) != child:
            raise ValueError(f"{runner}: {parent}+{offset} must call {name}")
        if text_bytes(runner, child, len(image), args.objdump) != image:
            raise ValueError(f"{runner}: {name} image mismatch")
        results[name] = dict(address=child, call=site, image_sha256=hashlib.sha256(image).hexdigest())
        origins[name] = child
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
    if set(images) != set(PATHS):
        raise ValueError("missing unsubscribe model")
    image = bytes(images[isa]["unsubscribe"])
    leaf = linked_address(runner, args.target, len(image), args.nm, ENTRY)
    if text_bytes(runner, leaf, len(image), args.objdump) != image:
        raise ValueError(f"{runner}: linked bytes disagree with {ENTRY}'s reviewed image")
    check_vector_entry(args.vectors_runner, system, isa, image, args.nm, args.objdump)
    callee = check_callees(args, images[isa], runner, False)
    vector_callee = check_callees(args, images[isa], args.vectors_runner, True)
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
