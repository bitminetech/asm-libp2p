#!/usr/bin/env python3
"""Check the linked fanout selection, its full call tree and caller setup."""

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
ENTRY = "libp2p_fanout_list"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 49, "x86_64": 57, "riscv64": 60}
SITES = {"arm64": (60, 28), "x86_64": (52, 25), "riscv64": (36, 32)}
BELOW = {"arm64": (20, 23), "x86_64": (12, 22), "riscv64": (8, 24)}
DRAW = {"arm64": (68, 21), "x86_64": (85, 20), "riscv64": (58, 25)}

CALLEES = {
    "arm64": [
        [
            52,
            "candidates"
        ],
        [
            76,
            "shuffle"
        ],
        [
            184,
            "candidates"
        ]
    ],
    "x86_64": [
        [
            85,
            "candidates"
        ],
        [
            127,
            "shuffle"
        ],
        [
            249,
            "candidates"
        ]
    ],
    "riscv64": [
        [
            68,
            "candidates"
        ],
        [
            100,
            "shuffle"
        ],
        [
            224,
            "candidates"
        ]
    ]
}
PATHS = {
    "arm64": {
        "libp2p_on_publish": [
            [
                1368,
                "f9429f69 f942a76a d37ae54a a9062be9 f9417769 a9077fe9 f941d769 f9400b8a a9082be9 f9429b60 8b000360 f942ab61 8b010361 8b151821 910183e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383 aa1403e4 91006365",
                "f94033e0"
            ]
        ],
        "libp2p_on_partial_peers": [
            [
                432,
                "f9429f69 f942a76a d37ae54a a9062be9 f9417769 a9077fe9 f941d769 f9400b8a a9082be9 f9429b60 8b000360 f942ab61 8b010361 8b151821 910183e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383 aa1403e4 91006365",
                "f94033e0"
            ]
        ]
    },
    "x86_64": {
        "libp2p_on_publish": [
            [
                1626,
                "498b8738050000 4889442420 498b8748050000 48c1e006 4889442428 498b87e8020000 4889442430 48c744243800000000 498b87a8030000 4889442440 498b4610 4889442448 498bbf30050000 4c01ff 498bb750050000 4c01fe 4c89e0 48c1e006 4801c6 488d542420 498d8e68120300 4989e8 4d8d4f18",
                "488b442420"
            ]
        ],
        "libp2p_on_partial_peers": [
            [
                486,
                "498b8738050000 4889442420 498b8748050000 48c1e006 4889442428 498b87e8020000 4889442430 48c744243800000000 498b87a8030000 4889442440 498b4610 4889442448 498bbf30050000 4c01ff 498bb750050000 4c01fe 4c89e0 48c1e006 4801c6 488d542420 498d8e68120300 4989e8 4d8d4f18",
                "488b442420"
            ]
        ]
    },
    "riscv64": {
        "libp2p_on_publish": [
            [
                942,
                "538cb283 f896 548cb283 029a fc96 2e8cb283 e116 e502 3a8cb283 e916 010d3283 ed16 530cb503 9566 550cb583 95e6 00699293 9596 1890 000316b7 26868693 96ea 874a 018c8793",
                "7546"
            ]
        ],
        "libp2p_on_partial_peers": [
            [
                342,
                "538cb283 f896 548cb283 029a fc96 2e8cb283 e116 e502 3a8cb283 e916 010d3283 ed16 530cb503 9566 550cb583 95e6 00699293 9596 1890 000316b7 26868693 96ea 874a 018c8793",
                "7546"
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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "fanout-list-test.o":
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
    entry = vector_address(runner, system, nm, "_test_fanout_list" if system == "macos" else "test_fanout_list")
    if text_bytes(runner, leaf, len(model), objdump) != model:
        raise ValueError(f"{runner}: vector executable has different {ENTRY} bytes")
    instructions = disassembly(runner, objdump, isa, f"--start-address={entry:#x}",
                               f"--stop-address={entry + 8:#x}")
    branch = BRANCH.match(instructions[0][2]) if instructions and instructions[0][0] == entry else None
    if not branch or branch[1] not in {"b", "j", "jmp", "jmpq"} or int(branch[2], 16) != leaf:
        raise ValueError(f"{runner}: direct test must tail-branch to {ENTRY}")


def crypto_address(runner, system, nm):
    if system != "macos":
        return vector_address(runner, system, nm, "crypto_sha256")
    linkmap = runner.with_suffix(".map").read_text()
    objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
    found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+_crypto_sha256$",
                       linkmap, re.M)
    if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "crypto-sha256.o":
        raise ValueError(f"{runner}: missing or ambiguous SHA-256 archive member")
    return int(found[0][0], 16)


def check_callees(args, model, runner, vector):
    system, isa = args.target.split("-", 1)
    offset, count = SITES[isa]
    top = bytearray(model["shuffle"])
    wrapper = bytearray(model["outer"])
    child = bytearray(model["wrapper"])
    sha = bytes(model["callee"])

    def address(symbol, length):
        if vector:
            return vector_address(runner, system, args.nm, symbol)
        return linked_address(runner, args.target, length, args.nm, symbol)

    leaf = address("libp2p_shuffle", len(top))
    draw = address("libp2p_random_below", len(wrapper))
    target = address("libp2p_random", len(child))
    digest = crypto_address(runner, system, args.nm)
    ranges = sorted([(leaf, len(top)), (draw, len(wrapper)), (target, len(child)), (digest, len(sha))])
    if any(a + length > b for (a, length), (b, _) in zip(ranges, ranges[1:])):
        raise ValueError(f"{runner}: overlapping shuffle, random_below, random or SHA-256 images")

    def bind(raw, source, pos, dest, default):
        fixed = relocation["encode_call"](isa, pos, relocation["signed"](default, 64))
        if raw[pos:pos + len(fixed)] != fixed:
            raise ValueError("unexpected default relocation")
        call = relocation["encode_call"](isa, source + pos, dest)
        if call_target(isa, source + pos, call) != dest:
            raise ValueError(f"{runner}: call at {source + pos:#x} does not reach {dest:#x}")
        raw[pos:pos + len(call)] = call
        if text_bytes(runner, source, len(raw), args.objdump) != raw:
            raise ValueError(f"{runner}: relocated image mismatch at {source:#x}")
        return call

    call = bind(top, leaf, offset, draw, model["below"])
    middle, draw_size = BELOW[isa]
    draw_call = bind(wrapper, draw, middle, target, model["draw"])
    inner, size = DRAW[isa]
    hash_call = bind(child, target, inner, digest, model["delta"])
    if text_bytes(runner, digest, len(sha), args.objdump) != sha:
        raise ValueError(f"{runner}: SHA-256 instruction or constant mismatch")
    listing = disassembly(runner, args.objdump, isa)
    body = [op for pc, _, op in listing if leaf <= pc < leaf + len(top)]
    if sum(draw <= pc < draw + len(wrapper) for pc, _, _ in listing) != draw_size:
        raise ValueError(f"{runner}: bounded draw instruction count changed")
    if len(body) != count or sum(target <= pc < target + len(child) for pc, _, _ in listing) != size:
        raise ValueError(f"{runner}: unexpected random instruction count")

    fanout = address(ENTRY, len(model["fanout"]))
    scan = bytes(model["candidates"])
    candidates = address("libp2p_candidates", len(scan))
    if text_bytes(runner, candidates, len(scan), args.objdump) != scan:
        raise ValueError(f"{runner}: candidate selection image mismatch")
    destinations = {"candidates": candidates, "shuffle": leaf}
    for pos, name in CALLEES[isa]:
        site = fanout + pos
        encoded = text_bytes(runner, site, 5 if isa == "x86_64" else 4, args.objdump)
        if call_target(isa, site, encoded) != destinations[name]:
            raise ValueError(f"{runner}: wrong {name} target at {site:#x}")
    return dict(candidates=candidates, shuffle=leaf, below=draw, random=target,
                sha256=digest, sha_image=hashlib.sha256(sha).hexdigest())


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
        raise ValueError("missing fanout model")
    image = bytes(images[isa]["fanout"])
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
