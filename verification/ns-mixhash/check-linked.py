#!/usr/bin/env python3
"""Check the linked ns_mixhash wrapper, its callers and the complete linked SHA-256 image."""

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
ENTRY = "libp2p_ns_mixhash"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

SITES = {"arm64": (24, 9), "x86_64": (35, 12), "riscv64": (36, 14)}

CALLS = {
    "arm64": (
        ("libp2p_ns_encrypt_hash", "a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 1308,
         "aa1603e1 aa1703e2 d2824600 f2a00040 f2c00000 f2e00000 8b000380 d2800709 f2a00029 d280030a a9002809 91008049 f9000809 b40000c2 9100e009 3840142a 3800152a f1000442 54ffffa1 910e8261", "8b1702c0"),
        ("libp2p_ns_decrypt_hash", "a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 1076,
         "aa1403e1 aa1503e2 d2824600 f2a00040 f2c00000 f2e00000 8b000380 d2800709 f2a00029 d280030a a9002809 91008049 f9000809 b40000c2 9100e009 3840142a 3800152a f1000442 54ffffa1 910e8261", "d2800000"),
        ("libp2p_noise_begin", "a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 160,
         "aa1303e1 d2800002 d2824600 f2a00040 f2c00000 f2e00000 8b000380 d2800709 f2a00029 d280030a a9002809 91008049 f9000809 b40000c2 9100e009 3840142a 3800152a f1000442 54ffffa1 910e8261", "91104261 91006360"),
        ("libp2p_noise_begin", "a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 592,
         "9110c261 d2800402 d2824600 f2a00040 f2c00000 f2e00000 8b000380 d2800709 f2a00029 d280030a a9002809 91008049 f9000809 b40000c2 9100e009 3840142a 3800152a f1000442 54ffffa1 910e8261", "aa1303e1"),
        ("libp2p_noise_begin", "a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 676,
         "aa1303e1 d2800002 d2824600 f2a00040 f2c00000 f2e00000 8b000380 d2800709 f2a00029 d280030a a9002809 91008049 f9000809 b40000c2 9100e009 3840142a 3800152a f1000442 54ffffa1 910e8261", "a94573fb"),
        ("libp2p_noise_message", "a9ac7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 404,
         "91114261 d2800402 d2824600 f2a00040 f2c00000 f2e00000 8b000380 d2800709 f2a00029 d280030a a9002809 91008049 f9000809 b40000c2 9100e009 3840142a 3800152a f1000442 54ffffa1 910e8261", "aa1303e0"),
        ("libp2p_noise_message", "a9ac7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 824,
         "9110c261 d2800402 d2824600 f2a00040 f2c00000 f2e00000 8b000380 d2800709 f2a00029 d280030a a9002809 91008049 f9000809 b40000c2 9100e009 3840142a 3800152a f1000442 54ffffa1 910e8261", "aa1303e0"),
        ("libp2p_noise_message", "a9ac7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 1672,
         "91114261 d2800402 d2824600 f2a00040 f2c00000 f2e00000 8b000380 d2800709 f2a00029 d280030a a9002809 91008049 f9000809 b40000c2 9100e009 3840142a 3800152a f1000442 54ffffa1 910e8261", "aa1303e0"),
    ),
    "x86_64": (
        ("libp2p_ns_encrypt_hash", "53 55 4154 4155 4156 4157 4881ecc8000000", 1358,
         "4c89ee 488b1424 498dbe30120200 488d4220 48894710 48c70738000100 48c7470818000000 31c9 4885d2 740f 8a040e 88440f38 48ffc1 4839d1 72f1 488db3a0030000", "4c89e8"),
        ("libp2p_ns_decrypt_hash", "53 55 4154 4155 4156 4157 4881ecc8000000", 1113,
         "4889ee 4c89e2 498dbe30120200 488d4220 48894710 48c70738000100 48c7470818000000 31c9 4885d2 740f 8a040e 88440f38 48ffc1 4839d1 72f1 488db3a0030000", "31c0"),
        ("libp2p_noise_begin", "53 55 4154 4155 4156 4157 4881ecc8000000", 195,
         "4889de 31d2 498dbe30120200 488d4220 48894710 48c70738000100 48c7470818000000 31c9 4885d2 740f 8a040e 88440f38 48ffc1 4839d1 72f1 488db3a0030000", "488db310040000 90 498d7f18"),
        ("libp2p_noise_begin", "53 55 4154 4155 4156 4157 4881ecc8000000", 663,
         "488db330040000 ba20000000 498dbe30120200 488d4220 48894710 48c70738000100 48c7470818000000 31c9 4885d2 740f 8a040e 88440f38 48ffc1 4839d1 72f1 488db3a0030000", "4889de"),
        ("libp2p_noise_begin", "53 55 4154 4155 4156 4157 4881ecc8000000", 732,
         "4889de 31d2 498dbe30120200 488d4220 48894710 48c70738000100 48c7470818000000 31c9 4885d2 740f 8a040e 88440f38 48ffc1 4839d1 72f1 488db3a0030000", "4881c4c8000000"),
        ("libp2p_noise_message", "53 55 4154 4155 4156 4157 4881ec08010000", 413,
         "488db350040000 ba20000000 498dbe30120200 488d4220 48894710 48c70738000100 48c7470818000000 31c9 4885d2 740f 8a040e 88440f38 48ffc1 4839d1 72f1 488db3a0030000", "4889df"),
        ("libp2p_noise_message", "53 55 4154 4155 4156 4157 4881ec08010000", 868,
         "488db330040000 ba20000000 498dbe30120200 488d4220 48894710 48c70738000100 48c7470818000000 31c9 4885d2 740f 8a040e 88440f38 48ffc1 4839d1 72f1 488db3a0030000", "4889df"),
        ("libp2p_noise_message", "53 55 4154 4155 4156 4157 4881ec08010000", 1807,
         "488db350040000 ba20000000 498dbe30120200 488d4220 48894710 48c70738000100 48c7470818000000 31c9 4885d2 740f 8a040e 88440f38 48ffc1 4839d1 72f1 488db3a0030000", "4889df"),
    ),
    "riscv64": (
        ("libp2p_ns_encrypt_hash", "716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de", 784,
         "85d2 8656 00021537 23050513 956a 62c1 03828293 00553023 42e1 00553423 02060293 00553823 ca19 03850293 0005c303 00628023 0585 0285 167d fa6d 3a048593", "015a0533"),
        ("libp2p_ns_decrypt_hash", "716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de", 666,
         "85ca 864e 00021537 23050513 956a 62c1 03828293 00553023 42e1 00553423 02060293 00553823 ca19 03850293 0005c303 00628023 0585 0285 167d fa6d 3a048593", "4501"),
        ("libp2p_noise_begin", "716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de", 162,
         "85a6 4601 00021537 23050513 956a 62c1 03828293 00553023 42e1 00553423 02060293 00553823 ca19 03850293 0005c303 00628023 0585 0285 167d fa6d 3a048593", "41048593 018c8513"),
        ("libp2p_noise_begin", "716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de", 462,
         "43048593 02000613 00021537 23050513 956a 62c1 03828293 00553023 42e1 00553423 02060293 00553823 ca19 03850293 0005c303 00628023 0585 0285 167d fa6d 3a048593", "85a6"),
        ("libp2p_noise_begin", "716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de", 530,
         "85a6 4601 00021537 23050513 956a 62c1 03828293 00553023 42e1 00553423 02060293 00553823 ca19 03850293 0005c303 00628023 0585 0285 167d fa6d 3a048593", "6082"),
        ("libp2p_noise_message", "714d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de", 272,
         "45048593 02000613 00021537 23050513 956a 62c1 03828293 00553023 42e1 00553423 02060293 00553823 ca19 03850293 0005c303 00628023 0585 0285 167d fa6d 3a048593", "8526"),
        ("libp2p_noise_message", "714d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de", 554,
         "43048593 02000613 00021537 23050513 956a 62c1 03828293 00553023 42e1 00553423 02060293 00553823 ca19 03850293 0005c303 00628023 0585 0285 167d fa6d 3a048593", "8526"),
        ("libp2p_noise_message", "714d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de", 1112,
         "45048593 02000613 00021537 23050513 956a 62c1 03828293 00553023 42e1 00553423 02060293 00553823 ca19 03850293 0005c303 00628023 0585 0285 167d fa6d 3a048593", "8526"),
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
            raise ValueError(f"{runner}: changed MixHash setup or continuation in {symbol}")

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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "ns-mixhash-test.o":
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
        raise ValueError(f"{runner}: relocated ns_mixhash image mismatch")
    if text_bytes(runner, target, len(callee), args.objdump) != callee:
        raise ValueError(f"{runner}: SHA-256 instruction or constant mismatch")
    listing = disassembly(runner, args.objdump, isa)
    body = [op for pc, _, op in listing if leaf <= pc < leaf + len(wrapper)]
    if len(body) != count:
        raise ValueError(f"{runner}: unexpected ns_mixhash instruction count")
    if vector:
        bridge = vector_address(runner, system, args.nm,
                                "_test_ns_mixhash" if system == "macos" else "test_ns_mixhash")
        ops = [op for pc, _, op in listing if pc == bridge]
        branch = BRANCH.match(ops[0]) if len(ops) == 1 else None
        if not branch or branch[1] not in ("b", "j", "jmp", "jmpq") or int(branch[2], 16) != leaf:
            raise ValueError(f"{runner}: vector entry must tail-branch to ns_mixhash")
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
        raise ValueError("expected all ns_mixhash ISA images")
    print(json.dumps(dict(target=args.target,
                          ordinary=verify(args, images[isa], runner, False),
                          vectors=verify(args, images[isa], args.vectors, True)), sort_keys=True))


if __name__ == "__main__":
    main()
