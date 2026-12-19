#!/usr/bin/env python3
"""Check the linked peer shuffle, its callers and the complete linked SHA-256 image."""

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
ENTRY = "libp2p_shuffle"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

SITES = {"arm64": (60, 28), "x86_64": (52, 25), "riscv64": (36, 32)}
BELOW = {"arm64": (20, 23), "x86_64": (12, 22), "riscv64": (8, 24)}
DRAW = {"arm64": (68, 21), "x86_64": (85, 20), "riscv64": (58, 25)}

CALLS = {
    "arm64": (
        ("libp2p_subscribe", "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 724,
         "aa0003f7 aa1603e0 aa1703e1 a90607ff 910183e1 91006362", "d2800018 eb17031f"),
        ("libp2p_fanout_list", "a9ba7bfd 910003fd a90107e0 a9020fe2 a90317e4 f9400046", 76,
         "a94203e1 f9400023 a9050fff 910143e1 f9401fe2",
         "a94107e0 a9420fe2 f9401be4"),
        ("libp2p_mesh_maintain", "a9b67bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 484,
         "aa0003f6 aa1503e0 aa1603e1 a90607ff 910183e1 91006362", "f9417769 cb180129"),
        ("libp2p_mesh_maintain", "a9b67bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 716,
         "9a963339 aa1503e0 cb1902c1 a90607f9 910183e1 91006362", "f9417779 f9418b69"),
        ("libp2p_mesh_maintain", "a9b67bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 1120,
         "aa0003f6 aa1503e0 aa1603e1 a90607ff 910183e1 91006362", "eb1902df 9a9932c1"),
        ("libp2p_mesh_maintain", "a9b67bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 1532,
         "aa0003f6 aa1503e0 aa1603e1 a90607ff 910183e1 91006362", "f941cb69 eb0902df"),
        ("libp2p_fanout_maintain", "a9ba7bfd 910003fd a90107e0 a9020fe2 a90317e4 f9400046", 260,
         "a94203e1 f9400023 a9050fff 910143e1 f9401fe2",
         "a94107e0 a9420fe2 f9401be4"),
        ("libp2p_emit_gossip", "a9aa7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 508,
         "8b180398 aa1803e0 aa1903e1 a90e07ff 910383e1 91006362", "9e630320 fd41b361"),
    ),
    "x86_64": (
        ("libp2p_subscribe", "53 55 4154 4155 4156 4157 4881ec48020000", 782,
         "4c89ef 4889c6 48c744242000000000 4889742428 488d742420 498d5718", "48c744240800000000 488b442408"),
        ("libp2p_fanout_list", "4883ec58 48893c24 4889742408 4889542410 48894c2418 4c89442420 4c894c2428", 127,
         "488b742410 488b7c2418 488b06 48c744244000000000 4889442448 488d742440 488b542428",
         "488b3c24 488b742408 488b542410"),
        ("libp2p_mesh_maintain", "53 55 4154 4155 4156 4157 4883ec68", 592,
         "4c89e7 4c89ee 48c744242000000000 4889742428 488d742420 498d5718", "498bb7e8020000 482b742408"),
        ("libp2p_mesh_maintain", "53 55 4154 4155 4156 4157 4883ec68", 873,
         "4c89ee 4829c6 4889442420 4889742428 488d742420 498d5718", "498b87e8020000 4889442410"),
        ("libp2p_mesh_maintain", "53 55 4154 4155 4156 4157 4883ec68", 1403,
         "4c89e7 4c89ee 48c744242000000000 4889742428 488d742420 498d5718", "488b742410 4939f5"),
        ("libp2p_mesh_maintain", "53 55 4154 4155 4156 4157 4883ec68", 1907,
         "4c89e7 4c89ee 48c744242000000000 4889742428 488d742420 498d5718", "498bb790030000 4939f5"),
        ("libp2p_fanout_maintain", "4883ec58 48893c24 4889742408 4889542410 48894c2418 4c89442420 4c894c2428", 312,
         "488b742410 488b7c2418 488b06 48c744244000000000 4889442448 488d742440 488b542428",
         "488b3c24 488b742408 488b542410"),
        ("libp2p_emit_gossip", "53 55 4154 4155 4156 4157 4881ec28010000", 644,
         "4889c7 488b742410 48c78424a000000000000000 4889b424a8000000 488db424a0000000 498d5718", "f2480f2a442410 f2410f598760030000"),
    ),
    "riscv64": (
        ("libp2p_subscribe", "d7010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 556,
         "8552 85d6 f882 fcae 188c 018c8613", "4b01 035b7863"),
        ("libp2p_fanout_list", "fa010113 04113c23 00a13023 00b13423 00c13823 00d13c23 02e13023 02f13423", 100,
         "01013583 01813503 0005b283 04013023 04513423 04010593 02813603",
         "00013503 00813583 01013603"),
        ("libp2p_mesh_maintain", "7171 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 346,
         "854e 85d2 f882 fcae 188c 018c8613", "2e8cb283 416282b3"),
        ("libp2p_mesh_maintain", "7171 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 518,
         "854e 417a05b3 f8de fcae 188c 018c8613", "2e8cbb83 310cb283"),
        ("libp2p_mesh_maintain", "7171 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 842,
         "854e 85d2 f882 fcae 188c 018c8613", "85d2 017a6363"),
        ("libp2p_mesh_maintain", "7171 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 1148,
         "854e 85d2 f882 fcae 188c 018c8613", "390cb283 85d2"),
        ("libp2p_fanout_maintain", "fa010113 04113c23 00a13023 00b13423 00c13823 00d13c23 02e13023 02f13423", 296,
         "01013583 01813503 0005b283 04013023 04513423 04010593 02813603",
         "00013503 00813583 01013603"),
        ("libp2p_emit_gossip", "7149 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 380,
         "855a 85de f982 fdae 198c 018c8613", "d23bf553 360cb587"),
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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "shuffle-test.o":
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
    top = bytearray(model["shuffle"])
    wrapper = bytearray(model["outer"])
    child = bytearray(model["wrapper"])
    sha = bytes(model["callee"])

    def address(symbol, length):
        if vector:
            return vector_address(runner, system, args.nm, symbol)
        return linked_address(runner, args.target, length, args.nm, symbol)

    leaf = address(ENTRY, len(top))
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
    if vector:
        bridge = vector_address(runner, system, args.nm,
                                "_test_shuffle" if system == "macos" else "test_shuffle")
        ops = [op for pc, _, op in listing if pc == bridge]
        branch = BRANCH.match(ops[0]) if len(ops) == 1 else None
        if not branch or branch[1] not in ("b", "j", "jmp", "jmpq") or int(branch[2], 16) != leaf:
            raise ValueError(f"{runner}: vector entry must tail-branch to shuffle")
        calls = [{"bridge": bridge}]
    else:
        calls = caller_edge(runner, args.target, isa, leaf, len(top), args.nm, listing)
    return dict(entry=ENTRY, address=leaf, runner_sha256=hashlib.sha256(runner.read_bytes()).hexdigest(),
                image_sha256=hashlib.sha256(top).hexdigest(), caller=calls,
                callee=dict(entry="libp2p_random_below", address=draw, call=leaf + offset,
                            instruction=call.hex(), image_sha256=hashlib.sha256(wrapper).hexdigest(),
                            callee=dict(entry="libp2p_random", address=target, call=draw + middle,
                                        instruction=draw_call.hex(), image_sha256=hashlib.sha256(child).hexdigest(),
                                        callee=dict(entry="crypto_sha256", address=digest, call=target + inner,
                                                    instruction=hash_call.hex(), image_sha256=hashlib.sha256(sha).hexdigest()))))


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
