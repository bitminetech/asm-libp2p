#!/usr/bin/env python3
"""Check the linked random wrapper, its callers and the complete linked SHA-256 image."""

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
ENTRY = "libp2p_random"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

SITES = {"arm64": (68, 21), "x86_64": (85, 20), "riscv64": (58, 25)}

CALLS = {
    "arm64": (
        ("libp2p_init", "a9b07bfd 910003fd a90153f3", 1600,
         "91034281 91006360", "91034280"),
        ("libp2p_init", "a9b07bfd 910003fd a90153f3", 1904,
         "910263e1 91006360", "910003e0"),
        ("libp2p_step", "a9b97bfd 910003fd a90153f3", 312,
         "91004341 91006360", "9400364d"),
        ("libp2p_random_below", "a9bf7bfd 910003fd d100c3ff f90013e1 910003e1", 20,
         "f90013e1 910003e1", "f94013e1 f94003e2"),
        ("libp2p_noise_begin", "a9b07bfd 910003fd a90153f3", 172,
         "91104261 91006360", "91104260"),
    ),
    "x86_64": (
        ("libp2p_init", "53 55 4154 4155", 2205,
         "488db5d0000000 90 498d7f18", "488dbdd0000000"),
        ("libp2p_init", "53 55 4154 4155", 2552,
         "488db424b8000000 90 498d7f18", "488d7c2420"),
        ("libp2p_step", "53 55 4154 4155", 268,
         "488d7710 90 498d7f18", "e8bae10000"),
        ("libp2p_random_below", "4883ec28 4889742420 4889e6", 12,
         "4889742420 4889e6", "488b742420 488b1424"),
        ("libp2p_noise_begin", "53 55 4154 4155", 212,
         "488db310040000 90 498d7f18", "488dbb10040000"),
    ),
    "riscv64": (
        ("libp2p_init", "d9010113 e006 e422 e826 ec4a", 1168,
         "0d090593 018c8513", "0d090513"),
        ("libp2p_init", "d9010113 e006 e422 e826 ec4a", 1434,
         "022c 018c8513", "1888"),
        ("libp2p_step", "7119 e006 e422 e826 ec4a", 228,
         "010c0593 018c8513", "2f90a0ef"),
        ("libp2p_random_below", "7179 f406 f02e 858a", 8,
         "f02e 858a", "7582 6282"),
        ("libp2p_noise_begin", "716d e006 e422 e826 ec4a", 174,
         "41048593 018c8513", "41048513"),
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

        if symbol == "libp2p_step":
            pc, encoding, _ = listing[site + 1]
            encoded = bytes.fromhex(encoding)
            encoded = encoded if isa == "x86_64" else encoded[::-1]
            quic = linked_address(runner, target, 1, nm, "libp2p_quic_actions")
            if call_target(isa, pc, encoded) != quic:
                raise ValueError(f"{runner}: step continuation must call libp2p_quic_actions")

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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "random-test.o":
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
    wrapper, callee = bytearray(model["wrapper"]), bytes(model["callee"])
    if vector:
        leaf = vector_address(runner, system, args.nm, ENTRY)
    else:
        leaf = linked_address(runner, args.target, len(wrapper), args.nm, ENTRY)
    target = crypto_address(runner, system, args.nm)
    if not (target + len(callee) <= leaf or leaf + len(wrapper) <= target):
        raise ValueError(f"{runner}: wrapper overlaps SHA-256")
    # Each theorem quantifies over the encoded immediate. Pin its default
    # instance and instantiate exactly the direct call, including opcode.
    fixed = relocation["encode_call"](isa, offset, model["delta"])
    if wrapper[offset:offset + len(fixed)] != fixed:
        raise ValueError("unexpected default relocation")
    call = relocation["encode_call"](isa, leaf + offset, target)
    if call_target(isa, leaf + offset, call) != target:
        raise ValueError(f"{runner}: SHA-256 call is out of range")
    wrapper[offset:offset + len(call)] = call
    if text_bytes(runner, leaf, len(wrapper), args.objdump) != wrapper:
        raise ValueError(f"{runner}: relocated random image mismatch")
    if text_bytes(runner, target, len(callee), args.objdump) != callee:
        raise ValueError(f"{runner}: SHA-256 instruction or constant mismatch")
    listing = disassembly(runner, args.objdump, isa)
    body = [op for pc, _, op in listing if leaf <= pc < leaf + len(wrapper)]
    if len(body) != count:
        raise ValueError(f"{runner}: unexpected random instruction count")
    if vector:
        bridge = vector_address(runner, system, args.nm,
                                "_test_random" if system == "macos" else "test_random")
        ops = [op for pc, _, op in listing if pc == bridge]
        branch = BRANCH.match(ops[0]) if len(ops) == 1 else None
        if not branch or branch[1] not in ("b", "j", "jmp", "jmpq") or int(branch[2], 16) != leaf:
            raise ValueError(f"{runner}: vector entry must tail-branch to random")
        calls = [{"bridge": bridge}]
    else:
        calls = caller_edge(runner, args.target, isa, leaf, len(wrapper), args.nm, listing)
    return dict(entry=ENTRY, address=leaf, runner_sha256=hashlib.sha256(runner.read_bytes()).hexdigest(),
                image_sha256=hashlib.sha256(wrapper).hexdigest(), caller=calls,
                callee=dict(entry="crypto_sha256", address=target, call=leaf + offset,
                            instruction=call.hex(), image_sha256=hashlib.sha256(callee).hexdigest()))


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
