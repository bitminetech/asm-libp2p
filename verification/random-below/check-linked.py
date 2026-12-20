#!/usr/bin/env python3
"""Check the linked bounded draw wrapper, its callers and the complete linked SHA-256 image."""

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
ENTRY = "libp2p_random_below"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

SITES = {"arm64": (20, 23), "x86_64": (12, 22), "riscv64": (8, 24)}
DRAW = {"arm64": (68, 21), "x86_64": (85, 20), "riscv64": (58, 25)}

CALLS = {
    "arm64": (
        ("libp2p_ctl_ihave", "a9a17bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 824,
         "f90033f8 910183e1 91006360", "f94033e0 8b0012e9"),
        ("libp2p_shuffle", "a9bf7bfd 910003fd d10083ff f9400023 f9400424 8b030803 f90007e2 f9000be3 f100049f 540001e9 f90003e4 d1000484 f9000fe4 f94007e0 910003e1", 60,
         "540001e9 f90003e4 d1000484 f9000fe4 f94007e0 910003e1", "f94003e2 f9400be3 f9400fe4 b8627865 b8647866 b8227866 b8247865 17fffff1 d2800000 910083ff a8c17bfd d65f03c0"),
        ("libp2p_emit_gossip", "a9aa7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 316,
         "f90033f8 910183e1 91006360", "f94033e0 d1000718"),
    ),
    "x86_64": (
        ("libp2p_ctl_ihave", "53 55 4154 4155 4156 4157 4881ecb8010000", 1000,
         "488d742408 498d7f18", "488b442408 48c1e004"),
        ("libp2p_shuffle", "4883ec28 488b06 488b4e08 488d0487 4889542408 4889442410 4883f901 763a 48890c24 4883e901 48894c2418 488b7c2408 4889e6", 52,
         "763a 48890c24 4883e901 48894c2418 488b7c2408 4889e6", "488b1424 488b442410 488b4c2418 448b0490 448b0c88 44890c90 44890488 ebc0 48c7c000000000 4883c428 c3"),
        ("libp2p_emit_gossip", "53 55 4154 4155 4156 4157 4881ec28010000", 365,
         "48897c2420 488d742420 498d7f18", "488b442420 48ff4c2408"),
    ),
    "riscv64": (
        ("libp2p_ctl_ihave", "7101 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 604,
         "f8da 188c 018c8513", "7546 00451293"),
        ("libp2p_shuffle", "7179 f406 0005b283 0085b303 028a 92aa e432 e816 4385 0263fa63 e01a 137d ec1a 6522 858a", 36,
         "0263fa63 e01a 137d ec1a 6522 858a", "6282 63c2 6362 028a 929e 00231e13 9e1e 0002ae83 000e2f03 01e2a023 01de2023 b7f1 4501 70a2 6145 00008067"),
        ("libp2p_emit_gossip", "7149 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 224,
         "f8da 188c 018c8513", "7546 1b7d"),
    ),
}


def caller_edge(runner, target, isa, leaf, length, nm, listing):
    indices = {address: index for index, (address, _, _) in enumerate(listing)}
    expected = {}
    for symbol, frame, offset, setup, after in CALLS[isa]:
        caller = linked_address(runner, target, 1, nm, "_" + symbol if target.startswith("macos-") and symbol in ("libp2p_step", "libp2p_init") else symbol)
        prefix, args, suffix = frame.split(), setup.split(), after.split()
        start, site = indices[caller], indices[caller + offset]
        expected[caller + offset] = (symbol, offset, setup, after)
        if ([raw for _, raw, _ in listing[start:start + len(prefix)]] != prefix
                or [raw for _, raw, _ in listing[site - len(args):site]] != args
                or [raw for _, raw, _ in listing[site + 1:site + 1 + len(suffix)]] != suffix):
            raise ValueError(f"{runner}: changed DRBG setup or continuation in {symbol}")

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
        symbol, offset, setup, after = expected.pop(address)
        edges.append({"caller": symbol, "offset": offset,
                      "setup": setup, "result": after})
    if expected:
        raise ValueError(f"{runner}: missing the original calls to {ENTRY}")
    return edges


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "random-below-test.o":
            raise ValueError(f"{runner}: expected one map definition of {symbol} in the vector object")
        return int(found[0][0], 16)
    symbols = subprocess.check_output([nm, "--defined-only", str(runner)], text=True)
    found = re.findall(r"^([0-9a-fA-F]+)\s+[tT]\s+" + re.escape(symbol) + r"$",
                       symbols, re.M)
    if len(found) != 1:
        raise ValueError(f"{runner}: expected one definition of {symbol}")
    return int(found[0], 16)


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


def verify(args, model, runner, vector):
    system, isa = args.target.split("-", 1)
    offset, count = SITES[isa]
    wrapper = bytearray(model["outer"])
    child = bytearray(model["wrapper"])
    sha = bytes(model["callee"])

    def address(symbol, length):
        if vector:
            return vector_address(runner, system, args.nm, symbol)
        return linked_address(runner, args.target, length, args.nm, symbol)

    leaf = address(ENTRY, len(wrapper))
    target = address("libp2p_random", len(child))
    digest = crypto_address(runner, system, args.nm)
    ranges = sorted([(leaf, len(wrapper)), (target, len(child)), (digest, len(sha))])
    if any(a + length > b for (a, length), (b, _) in zip(ranges, ranges[1:])):
        raise ValueError(f"{runner}: overlapping random_below, random or SHA-256 images")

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

    call = bind(wrapper, leaf, offset, target, model["draw"])
    inner, size = DRAW[isa]
    hash_call = bind(child, target, inner, digest, model["delta"])
    if text_bytes(runner, digest, len(sha), args.objdump) != sha:
        raise ValueError(f"{runner}: SHA-256 instruction or constant mismatch")
    listing = disassembly(runner, args.objdump, isa)
    body = [op for pc, _, op in listing if leaf <= pc < leaf + len(wrapper)]
    if len(body) != count or sum(target <= pc < target + len(child) for pc, _, _ in listing) != size:
        raise ValueError(f"{runner}: unexpected random instruction count")
    if vector:
        bridge = vector_address(runner, system, args.nm,
                                "_test_random_below" if system == "macos" else "test_random_below")
        ops = [op for pc, _, op in listing if pc == bridge]
        branch = BRANCH.match(ops[0]) if len(ops) == 1 else None
        if not branch or branch[1] not in ("b", "j", "jmp", "jmpq") or int(branch[2], 16) != leaf:
            raise ValueError(f"{runner}: vector entry must tail-branch to random_below")
        calls = [{"bridge": bridge}]
    else:
        calls = caller_edge(runner, args.target, isa, leaf, len(wrapper), args.nm, listing)
    return dict(entry=ENTRY, address=leaf, runner_sha256=hashlib.sha256(runner.read_bytes()).hexdigest(),
                image_sha256=hashlib.sha256(wrapper).hexdigest(), caller=calls,
                callee=dict(entry="libp2p_random", address=target, call=leaf + offset,
                            instruction=call.hex(), image_sha256=hashlib.sha256(child).hexdigest(),
                            callee=dict(entry="crypto_sha256", address=digest, call=target + inner,
                                        instruction=hash_call.hex(), image_sha256=hashlib.sha256(sha).hexdigest())))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--runner", type=Path)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--vectors", type=Path, required=True)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    system, isa = args.target.split("-", 1)
    runner = args.runner or ROOT / "build" / args.target / ("runner.exe" if system == "windows" else "runner")
    images = json.loads(args.model.read_text())
    if set(images) != set(SITES):
        raise ValueError("expected all random ISA images")
    print(json.dumps(dict(target=args.target,
                          ordinary=verify(args, images[isa], runner, False),
                          vectors=verify(args, images[isa], args.vectors, True)), sort_keys=True))


if __name__ == "__main__":
    main()
