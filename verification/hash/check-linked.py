#!/usr/bin/env python3
"""Bind the FNV theorem and argument staging to all seven real hash calls."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess

ROOT = Path(__file__).resolve().parents[2]
shared = runpy.run_path(str(ROOT / "tests/verify/wake_at_linked_image.py"))
TARGETS = shared["TARGETS"]
linked_address = shared["linked_address"]
text_bytes = shared["text_bytes"]
disassembly = shared["disassembly"]

RETAINED = {
    name: runpy.run_path(str(ROOT / "verification" / name / "check-linked.py"))
    for name in ("seen-args-keep", "seen-args", "mc-args")
}
LEAF = "libp2p_hash"
CALLS = {"call", "callq", "bl", "jal"}
JUMPS = {"jmp", "jmpq", "b", "j"}
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")

# Caller-relative addresses, argument preparation and first use of the stored result.
EDGES = {
    "arm64": (
        ("topic_find", 0x64, "aa0203e0 910183e1 9101a3e2", "f94037e0 aa0003f5"),
        ("topic_get", 0x188, "910042c1 910082c0 910183e2", "f94033e0 f9000ec0"),
        ("idx_find", 0x7c, "aa0203e0 910183e1 9101a3e2", "f94037e0 9ad40809"),
        ("idx_del", 0x44, "91000141 91002140 910183e2", "f94033e0 9ad40809"),
        ("idx_del", 0xa0, "91000141 91002140 910183e2", "f94033e0 9ad40809"),
        ("seen_add", 0x194, "91000301 91002300 9101c3e2", "f9403be0 f9003be0"),
        ("mc_put", 0x1b8, "91000321 91002320 910183e2", "f94033e0 aa0003e3"),
    ),
    "x86_64": (
        ("topic_find", 0x56, "4889d7 488d742420 488d542428", "488b442428 4989c4"),
        ("topic_get", 0x1a2, "498d7510 498d7d20 488d542428", "488b442428 49894518"),
        ("idx_find", 0x68, "4889d7 488d742420 488d542428", "488b442428 31d2"),
        ("idx_del", 0x36, "498d30 498d7808 488d542420", "488b442420 31d2"),
        ("idx_del", 0xae, "488d31 488d7908 488d542420", "488b442420 31d2"),
        ("seen_add", 0x1b5, "488d30 488d7808 488d542438", "488b442438 4889442438"),
        ("mc_put", 0x1ff, "488d30 488d7808 488d542428", "488b442428 4889c1"),
    ),
    "riscv64": (
        ("topic_find", 0x54, "8532 188c 18b0", "7566 89aa"),
        ("topic_get", 0xf8, "010a0593 020a0513 1890", "7546 00aa3c23"),
        ("idx_find", 0x60, "8532 188c 18b0", "7566 03257bb3"),
        ("idx_del", 0x3c, "8596 00828513 1890", "7546 03257ab3"),
        ("idx_del", 0x8c, "8596 00828513 1890", "7546 032572b3"),
        ("seen_add", 0x104, "85da 008b0513 0110", "650a e12a"),
        ("mc_put", 0x118, "85de 008b8513 1890", "7546 86aa"),
    ),
}

# Exact frame prologues and packed-key staging, including length and alignment checks.
FRAMES = {
    "arm64": {
        "topic_find": ("a9a67bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 0x24,
            "f104003f 540008a8 f90033e1 910283e2 f240081f 54000120 d2800003 eb01007f 540000a2 38636804 38236844 91000463 17fffffb"),
        "topic_get": ("a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", None, ""),
        "idx_find": ("a9b47bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 0x3c,
            "f100803f 54000848 f90033e1 910283e2 f240081f 54000120 d2800003 eb01007f 540000a2 38636804 38236844 91000463 17fffffb"),
        "idx_del": ("a9b97bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", None, ""),
        "seen_add": ("a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", None, ""),
        "mc_put": ("a9ae7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", None, ""),
    },
    "x86_64": {
        "topic_find": ("53 55 4154 4155 4156 4157 4881ec68010000", 0x17,
            "4881fe00010000 0f8737010000 4889742420 488d542460 48f7c707000000 7415 31c9 4839f1 730b 8a040f 88040a 48ffc1 ebf0"),
        "topic_get": ("53 55 4154 4155 4156 4157 4881ecc8000000", None, ""),
        "idx_find": ("53 55 4154 4155 4156 4157 4881ec88000000", 0x2c,
            "4883fe20 0f8732010000 4889742420 488d542460 48f7c707000000 7415 31c9 4839f1 730b 8a040f 88040a 48ffc1 ebf0"),
        "idx_del": ("53 55 4154 4155 4156 4157 4883ec38", None, ""),
        "seen_add": ("53 55 4154 4155 4156 4157 4881ecc8000000", None, ""),
        "mc_put": ("53 55 4154 4155 4156 4157 4881ece8000000", None, ""),
    },
    "riscv64": {
        "topic_find": ("7161 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 0x20,
            "10000293 0cb2ea63 f8ae 1910 00757293 02028063 4281 00b2fc63 00550333 00034303 005603b3 00638023 0285 b7ed"),
        "topic_get": ("716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", None, ""),
        "idx_find": ("7155 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 0x2c,
            "02000293 0cb2e863 f8ae 1910 00757293 02028063 4281 00b2fc63 00550333 00034303 005603b3 00638023"),
        "idx_del": ("7119 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", None, ""),
        "seen_add": ("716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", None, ""),
        "mc_put": ("7169 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", None, ""),
    },
}

def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "hash-test.o":
            raise ValueError(f"{runner}: expected one map definition of {symbol} in the vector object")
        return int(found[0][0], 16)
    symbols = subprocess.check_output([nm, "--defined-only", str(runner)], text=True)
    found = re.findall(r"^([0-9a-fA-F]+)\s+[tT]\s+" + re.escape(symbol) + r"$",
                       symbols, re.M)
    if len(found) != 1:
        raise ValueError(f"{runner}: expected one definition of {symbol}")
    return int(found[0], 16)


def check_vector_entry(runner, system, isa, model, nm, objdump):
    leaf = vector_address(runner, system, nm, LEAF)
    direct = ("_" if system == "macos" else "") + "test_libp2p_hash"
    entry = vector_address(runner, system, nm, direct)
    if text_bytes(runner, leaf, len(model), objdump) != model:
        raise ValueError(f"{runner}: vector executable has different {LEAF} bytes")
    listing = disassembly(runner, objdump, isa)
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    if not resolved(listing[positions[entry]][2], JUMPS, leaf):
        raise ValueError(f"{runner}: direct test must tail-branch to {LEAF}")



X86_OPS = (
    (3, "mov rsi, qword ptr [rsi]"), (10, "movabs rax, -0x340d631b7bdddcdb"),
    (10, "movabs r8, 0x100000001b3"), (3, "test rsi, rsi"), (2, "je +0x2e"),
    (3, "movzx ecx, byte ptr [rdi]"), (3, "xor rax, rcx"), (4, "imul rax, r8"),
    (3, "inc rdi"), (3, "dec rsi"), (2, "jmp +0x17"),
    (3, "mov qword ptr [rdx], rax"), (2, "xor eax, eax"), (1, "ret"),
)

def check_x86(listing, leaf, size):
    rows = []
    for address, raw, operation in listing:
        if leaf <= address < leaf + size:
            branch = BRANCH.match(operation)
            if branch:
                operation = f"{branch[1]} +{int(branch[2], 16) - leaf:#x}"
            rows.append((len(raw) // 2, operation))
    if rows != list(X86_OPS):
        raise ValueError(f"x86 {LEAF} decode differs: {rows}")
    return len(rows)



def resolved(operation, choices, destination):
    branch = BRANCH.match(operation)
    return bool(branch and branch[1] in choices and int(branch[2], 16) == destination)


def check_callers(runner, target, isa, listing, leaf, size, nm):
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    addresses = {name: linked_address(runner, target, 1, nm, "libp2p_" + name)
                 for name in FRAMES[isa]}
    for name, (frame, start, staging) in FRAMES[isa].items():
        origin = addresses[name]
        frame = frame.split()
        first = positions[origin]
        if [row[1] for row in listing[first:first + len(frame)]] != frame:
            raise ValueError(f"{runner}: {name} frame allocation differs")
        if start is not None:
            at = positions[origin + start]
            expected = staging.split()
            if [row[1] for row in listing[at:at + len(expected)]] != expected:
                raise ValueError(f"{runner}: {name} packed slice preparation differs")

    expected = {addresses[name] + off: (name, off, setup.split(), use.split())
                for name, off, setup, use in EDGES[isa]}
    edges = []
    for at, (pc, _, operation) in enumerate(listing):
        branch = BRANCH.match(operation)
        if not branch or leaf <= pc < leaf + size or not leaf <= int(branch[2], 16) < leaf + size:
            continue
        record = expected.pop(pc, None)
        if record is None or not resolved(operation, CALLS, leaf):
            raise ValueError(f"{runner}: unexpected entry to {LEAF} at {pc:#x}")
        name, offset, setup, use = record
        if ([row[1] for row in listing[at - len(setup):at]] != setup or
                [row[1] for row in listing[at + 1:at + 1 + len(use)]] != use):
            raise ValueError(f"{runner}: {name}+{offset:#x} argument or result use differs")
        edges.append(dict(caller="libp2p_" + name, offset=offset, setup=setup, result=use))
    if expected or len(edges) != 7:
        raise ValueError(f"{runner}: expected seven linked hash calls")
    return edges


def check_retained(runner, target, isa, model, nm, objdump, listing):
    receipts = {}
    for name, verifier in RETAINED.items():
        image = bytes(model[name + "-" + isa])
        address = linked_address(runner, target, len(image), nm, verifier.get("LEAF") or verifier["ENTRY"])
        if text_bytes(runner, address, len(image), objdump) != image:
            raise ValueError(f"{runner}: retained {name} image differs")
        if name == "seen-args-keep":
            calls = verifier["caller_edge"](runner, target, isa, address, len(image), nm, listing)
        elif name == "mc-args":
            calls = verifier["check_callers"](runner, target, isa, address, len(image), nm, listing)
        else:
            calls = verifier["check_callers"](runner, target, isa, address, nm, listing)
        receipts[name] = dict(calls=calls, image_sha256=hashlib.sha256(image).hexdigest())
    return receipts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--runner", type=Path, required=True)
    parser.add_argument("--vectors-runner", type=Path, required=True)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    system, isa = args.target.split("-", 1)
    model = json.loads(args.model.read_text())
    expected = bytes(model[isa])
    leaf = linked_address(args.runner, args.target, len(expected), args.nm, LEAF)
    actual = text_bytes(args.runner, leaf, len(expected), args.objdump)
    if expected != actual:
        raise ValueError(f"{args.runner}: {LEAF} image differs at {leaf:#x}")
    check_vector_entry(args.vectors_runner, system, isa, expected, args.nm, args.objdump)
    listing = disassembly(args.runner, args.objdump, isa)
    receipt = dict(target=args.target, entry=LEAF, address=leaf, image_bytes=len(actual),
                   image_sha256=hashlib.sha256(actual).hexdigest(),
                   runner_sha256=hashlib.sha256(args.runner.read_bytes()).hexdigest(),
                   vectors_sha256=hashlib.sha256(args.vectors_runner.read_bytes()).hexdigest(),
                   calls=check_callers(args.runner, args.target, isa, listing, leaf, len(expected), args.nm),
                   earlier=check_retained(args.runner, args.target, isa, model, args.nm, args.objdump, listing))
    if isa == "x86_64":
        receipt["decoded_instructions"] = check_x86(listing, leaf, len(expected))
    print(json.dumps(receipt, sort_keys=True))


if __name__ == "__main__":
    main()
