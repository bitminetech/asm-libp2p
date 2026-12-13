#!/usr/bin/env python3
"""Bind the Decay leaf, the five live calls, and the direct-vector entry to each runner."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy

ROOT = Path(__file__).resolve().parents[2]
SHARED = runpy.run_path(str(ROOT / "tests/verify/wake_at_linked_image.py"))
RELOCATION = runpy.run_path(str(ROOT / "verification/peer/check-linked.py"))["RELOCATION"]
TARGETS = SHARED["TARGETS"]
ENTRY = "libp2p_decay"
CALLER = "libp2p_score_decay"
BRIDGE = "test_libp2p_decay"
CALL = re.compile(r"^(callq?|bl|jal|jmpq?|b|j) (?:ra, )?(0x[0-9a-f]+)(?:\s|$)")

PROLOGUES = {
    "arm64": "a9b67bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb",
    "x86_64": "53 55 4154 4155 4156 4157 4883ec68",
    "riscv64": "7171 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee",
}
SITES = {
    "arm64": (
        (220, "aa0003f7 9100a2c1 910062e0 910f4362", "910102c1"),
        (236, "910102c1 910082e0 910f4362", "9101c2c1"),
        (252, "9101c2c1 9100a2e0 910f4362", "910202c1"),
        (268, "910202c1 9100c2e0 910f4362", "910006b5"),
        (292, "91102361 91020260 910f4362", "91000694"),
    ),
    "x86_64": (
        (269, "48890424 498d7528 488d7818 498d97d0030000", "498d7540"),
        (293, "498d7540 488b3c24 4883c720 498d97d0030000", "498d7570"),
        (317, "498d7570 488b3c24 4883c728 498d97d0030000", "498db580000000"),
        (344, "498db580000000 488b3c24 4883c730 498d97d0030000", "49ffc4"),
        (378, "498db708040000 488dbb80000000 498d97d0030000", "48ffc5"),
    ),
    "riscv64": (
        (144, "8aaa 028a0593 018a8513 3d0c8613", "040a0593"),
        (160, "040a0593 020a8513 3d0c8613", "070a0593"),
        (176, "070a0593 028a8513 3d0c8613", "080a0593"),
        (192, "080a0593 030a8513 3d0c8613", "0985"),
        (212, "408c8593 08048513 3d0c8613", "0905"),
    ),
}
COUNTERS = ("P2", "P3", "P3b", "P4", "P7")
X86_OPS = (
    "movsd xmm1, qword ptr [rdi]", "movsd xmm0, qword ptr [rsi]", "mulsd xmm1, xmm0",
    "movsd xmm2, qword ptr [rdx]", "movq rcx, xmm1", "movabs rax, 0x7fffffffffffffff",
    "and rcx, rax", "movq xmm3, rcx", "ucomisd xmm2, xmm3", "jbe +49",
    "xorpd xmm1, xmm1", "movsd qword ptr [rdi], xmm1", "xor eax, eax", "ret",
)


def known_symbol(args, runner, vectors, name, size):
    if not (vectors and args.target.startswith("macos-")):
        return SHARED["linked_address"](runner, args.target, size, args.nm, name)
    link_map = runner.with_suffix(".map").read_text()
    objects = {int(idx): path for idx, path in re.findall(r"^\[\s*(\d+)\]\s+(.+)$", link_map, re.M)}
    entries = re.findall(
        rf"^0x([0-9A-Fa-f]+)\s+0x([0-9A-Fa-f]+)\s+\[\s*(\d+)\]\s+_?{name}$", link_map, re.M)
    if len(entries) != 1:
        raise ValueError(f"{runner}: missing or duplicate vector symbol {name}")
    address, extent, index = (int(value, radix) for value, radix in zip(entries[0], (16, 16, 10)))
    if extent < size or not objects.get(index, "").endswith("/decay-test.o"):
        raise ValueError(f"{runner}: unexpected vector object for {name}")
    return address


def check(args, runner, image, vectors=False):
    isa = args.target.split("-", 1)[1]
    entry = known_symbol(args, runner, vectors, ENTRY, len(image))
    caller = known_symbol(args, runner, vectors, CALLER, 1)
    actual = SHARED["text_bytes"](runner, entry, len(image), args.objdump)
    if actual != image:
        raise ValueError(f"{runner}: linked Decay bytes disagree with the model")
    listing = SHARED["disassembly"](runner, args.objdump, isa)
    by_address = {pc: index for index, (pc, _, _) in enumerate(listing)}
    start = by_address[caller]
    prologue = PROLOGUES[isa].split()
    if [row[1] for row in listing[start:start + len(prologue)]] != prologue:
        raise ValueError(f"{runner}: loop caller frame differs")

    if isa == "x86_64":
        normalized = []
        for pc, _, op in listing[by_address[entry]:]:
            if pc >= entry + len(image):
                break
            branch = re.match(r"^jbe (0x[0-9a-f]+)", op)
            if branch:
                op = f"jbe +{int(branch[1], 16) - entry}"
            normalized.append(op)
        if tuple(normalized) != X86_OPS:
            raise ValueError(f"{runner}: x86 decode differs: {normalized}")

    expected = {caller + offset for offset, _, _ in SITES[isa]}
    if vectors:
        bridge = known_symbol(args, runner, vectors, BRIDGE, 1)
        expected.add(bridge)
        if listing[by_address[bridge]][2].split()[0] not in {"b", "j", "jmp", "jmpq"}:
            raise ValueError(f"{runner}: vector bridge does not tail-call the leaf")
    observed = {pc for pc, _, op in listing if (edge := CALL.match(op)) and int(edge[2], 16) == entry}
    if observed != expected:
        raise ValueError(f"{runner}: unexpected direct edge set {sorted(observed)}")

    for offset, setup, resume in SITES[isa]:
        pc = caller + offset
        index = by_address[pc]
        words = setup.split()
        raw = bytes.fromhex(listing[index][1])
        if isa != "x86_64":
            raw = raw[::-1]
        if RELOCATION["call_target"](isa, pc, raw) != entry:
            raise ValueError(f"{runner}: Decay call encoding differs at {offset}")
        if [r[1] for r in listing[index - len(words):index]] != words or listing[index + 1][1] != resume:
            raise ValueError(f"{runner}: Decay argument setup or resume differs at {offset}")

    evidence = {
        "address": entry,
        "image_sha256": hashlib.sha256(actual).hexdigest(),
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "calls": dict(zip(COUNTERS, (offset for offset, _, _ in SITES[isa]))),
    }
    if not vectors:
        earlier = {}
        for function in ("params", "pt", "peer_at"):
            guard = runpy.run_path(str(ROOT / f"tests/verify/{function}_linked_image.py"))
            leaf = guard["linked_address"](runner, args.target, 1, args.nm, guard["LEAF"])
            edges = guard["check_callers"](runner, args.target, isa, leaf, args.nm, listing)
            earlier[function] = len(edges)
        evidence["earlier_edges"] = earlier
    return evidence



if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--runner", type=Path, required=True)
    parser.add_argument("--vectors", type=Path, required=True)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    options = parser.parse_args()
    models = json.loads(options.model.read_text())
    if set(models) != {"arm64", "x86_64", "riscv64"}:
        raise ValueError("expected exactly three Decay models")
    expected_image = bytes(models[options.target.split("-", 1)[1]])
    print(json.dumps({"target": options.target, "ordinary": check(options, options.runner, expected_image),
                      "vectors": check(options, options.vectors, expected_image, vectors=True)}, sort_keys=True))
