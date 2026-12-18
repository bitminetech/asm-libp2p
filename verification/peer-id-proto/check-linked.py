#!/usr/bin/env python3
"""Check the linked peer_id_proto wrapper, its caller and the complete linked SHA-256 image."""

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
ENTRY = "libp2p_peer_id_proto"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

SITES = {"arm64": (72, 21), "x86_64": (90, 26), "riscv64": (104, 31)}

CALLS = {
    "arm64": (
        ("libp2p_q_connected", "a9ad7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 516,
         "910183e0 d2801309 d280030a a9002809 f9402a62 f9000802 a901fc1f a902fc1f a903fc1f 91016261 91006003 b40000a2 38401429 38001469 f1000442 54ffffa1 9103e3e1",
         "3943ffe2 91000842 f9030e82 91188280 9103fbe1 38401429 38001409 f1000442 54ffffa1 aa1403e0"),
    ),
    "x86_64": (
        ("libp2p_q_connected", "53 55 4154 4155 4156 4157 4881ecf8000000 4889fb", 572,
         "488d7c2420 488b5350 48895710 48c70798000000 48c7470818000000 31c9 48894f18 48894f20 48894f28 48894f30 48894f38 48894f40 4885d2 7410 8a440b58 88440f18 48ffc1 4839d1 72f0 488db424b8000000",
         "0fb69424bf000000 4883c202 48899518060000 31c9 8a840cbe000000 88840d20060000 48ffc1 4839d1 72ea 4889ef"),
    ),
    "riscv64": (
        ("libp2p_q_connected", "7129 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 84aa", 360,
         "1888 09800293 00553023 42e1 00553423 68b0 e910 00053c23 02053023 02053423 02053823 02053c23 04053023 05848593 01850693 ca09 0005c283 00568023 0585 0685 167d fa6d 022c",
         "10f14603 0609 60c93c23 62090513 10e10593 0005c283 00550023 0585 0505 167d fa6d 854a"),
    ),
}


def caller_edge(runner, target, isa, leaf, length, nm, listing):
    indices = {address: index for index, (address, _, _) in enumerate(listing)}
    expected = {}
    for symbol, frame, offset, setup, after in CALLS[isa]:
        caller = linked_address(runner, target, 1, nm, symbol)
        prefix, args, suffix = frame.split(), setup.split(), after.split()
        start, site = indices[caller], indices[caller + offset]
        expected[caller + offset] = (symbol, offset, setup, after)
        if ([raw for _, raw, _ in listing[start:start + len(prefix)]] != prefix
                or [raw for _, raw, _ in listing[site - len(args):site]] != args
                or [raw for _, raw, _ in listing[site + 1:site + 1 + len(suffix)]] != suffix):
            raise ValueError(f"{runner}: changed peer ID setup or continuation in {symbol}")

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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "peer-id-proto-test.o":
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
        raise ValueError(f"{runner}: relocated peer_id_proto image mismatch")
    if text_bytes(runner, target, len(callee), args.objdump) != callee:
        raise ValueError(f"{runner}: SHA-256 instruction or constant mismatch")
    listing = disassembly(runner, args.objdump, isa)
    body = [op for pc, _, op in listing if leaf <= pc < leaf + len(wrapper)]
    if len(body) != count:
        raise ValueError(f"{runner}: unexpected peer_id_proto instruction count")
    if vector:
        bridge = vector_address(runner, system, args.nm,
                                "_test_peer_id_proto" if system == "macos" else "test_peer_id_proto")
        ops = [op for pc, _, op in listing if pc == bridge]
        branch = BRANCH.match(ops[0]) if len(ops) == 1 else None
        if not branch or branch[1] not in ("b", "j", "jmp", "jmpq") or int(branch[2], 16) != leaf:
            raise ValueError(f"{runner}: vector entry must tail-branch to peer_id_proto")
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
        raise ValueError("expected all peer_id_proto ISA images")
    print(json.dumps(dict(target=args.target,
                          ordinary=verify(args, images[isa], runner, False),
                          vectors=verify(args, images[isa], args.vectors, True)), sort_keys=True))


if __name__ == "__main__":
    main()
