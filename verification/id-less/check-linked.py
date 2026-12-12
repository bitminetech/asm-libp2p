#!/usr/bin/env python3
"""Compare linked IdLess instructions and portable caller frames with the reviewed images."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess

shared = runpy.run_path(str(Path(__file__).resolve().parents[2] / "tests/verify/wake_at_linked_image.py"))
retained = {
    name: runpy.run_path(str(Path(__file__).resolve().parents[2] / f"tests/verify/{name}_linked_image.py"))
    for name in ("handle", "peer_other", "peer_conns")
}
ROOT, TARGETS = shared["ROOT"], shared["TARGETS"]
linked_address = shared["linked_address"]
text_bytes = shared["text_bytes"]
disassembly = shared["disassembly"]
LEAF = "libp2p_id_less"
CALLER = "libp2p_peer_bind"
CALLS = {"call", "callq", "bl", "jal"}
JUMPS = {"jmp", "jmpq", "b", "j"}
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")

# Exact allocation, aligned result word, argument setup and outcome use.
FRAMES = {
    "arm64": (0, "a9ae7bfd", 0x10c, 96,
        "91028360 91026361 91188262 91186263 910183e4",
        "f94033e0 f9400669 92400129 eb09001f 540021c1", 0x558),
    "x86_64": (10, "4881ece8000000", 0x16a, 32,
        "498dbfa0000000 498db798000000 488d9320060000 488d8b18060000 4c8d442420",
        "488b442420 488b4b08 4883e101 4839c8 0f855c050000", 0x6e1),
    "riscv64": (0, "7169", 0xe2, 112,
        "0a0c8513 098c8593 62048613 61848693 1898",
        "7546 0084b283 0012f293 2e551263", 0x3d4),
}

def resolved(operation, choices, destination):
    branch = BRANCH.match(operation)
    return bool(branch and branch[1] in choices and int(branch[2], 16) == destination)


def check_callers(runner, target, isa, listing, leaf, size, nm):
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    frame_offset, allocation, call, slot, setup, follow, reject = FRAMES[isa]
    caller = linked_address(runner, target, reject + 1, nm, CALLER)
    address = caller + call
    if listing[positions[caller + frame_offset]][1] != allocation:
        raise ValueError(f"{runner}: {CALLER} frame allocation differs")
    at = positions[address]
    prefix, suffix = setup.split(), follow.split()
    if [raw for _, raw, _ in listing[at - len(prefix):at]] != prefix:
        raise ValueError(f"{runner}: {CALLER} does not pass the reviewed peer ID buffers")
    if not resolved(listing[at][2], CALLS, leaf):
        raise ValueError(f"{runner}: {CALLER} does not resolve to {LEAF}")
    if [raw for _, raw, _ in listing[at + 1:at + 1 + len(suffix)]] != suffix:
        raise ValueError(f"{runner}: {CALLER} does not compare the returned ordering with the dialer")
    if not resolved(listing[at + len(suffix)][2], {"b.ne", "bne", "jne"}, caller + reject):
        raise ValueError(f"{runner}: {CALLER} rejection does not resolve to the reviewed edge")
    edges = set()
    for pc, _, operation in listing:
        branch = BRANCH.match(operation)
        if branch and not leaf <= pc < leaf + size and leaf <= int(branch[2], 16) < leaf + size:
            edges.add(pc)
    if edges != {address}:
        raise ValueError(f"{runner}: unexpected {LEAF} callers {sorted(edges)}")
    return dict(caller=CALLER, offset=call, result_slot=slot, reject=reject)


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "id-less-test.o":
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
    direct = ("_" if system == "macos" else "") + "test_libp2p_id_less"
    entry = vector_address(runner, system, nm, direct)
    if text_bytes(runner, leaf, len(model), objdump) != model:
        raise ValueError(f"{runner}: vector executable has different {LEAF} bytes")
    listing = disassembly(runner, objdump, isa)
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    if not resolved(listing[positions[entry]][2], JUMPS, leaf):
        raise ValueError(f"{runner}: direct test must tail-branch to {LEAF}")


X86_OPS = (
    (3, "mov rsi, qword ptr [rsi]"), (3, "mov rcx, qword ptr [rcx]"),
    (3, "mov r10, r8"), (3, "mov r8, rsi"), (3, "cmp r8, rcx"), (4, "cmova r8, rcx"),
    (3, "test r8, r8"), (2, "je +0x31"), (3, "movzx eax, byte ptr [rdi]"),
    (4, "movzx r9d, byte ptr [rdx]"), (3, "inc rdi"), (3, "inc rdx"),
    (3, "cmp eax, r9d"), (2, "jb +0x3a"), (2, "ja +0x36"), (3, "dec r8"),
    (2, "jmp +0x13"), (3, "cmp rsi, rcx"), (2, "jb +0x3a"), (2, "xor eax, eax"),
    (2, "jmp +0x3f"), (5, "mov eax, 0x1"), (3, "mov qword ptr [r10], rax"),
    (2, "xor eax, eax"), (1, "ret"),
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


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--runner", type=Path)
    parser.add_argument("--vectors-runner", type=Path, required=True)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    options = parser.parse_args()
    os_name, isa = options.target.split("-", 1)
    runner = options.runner or ROOT / "build" / options.target / ("runner.exe" if os_name == "windows" else "runner")
    model = json.loads(options.model.read_text())
    architectures = {"arm64", "x86_64", "riscv64"}
    if set(model) != architectures | {name + "-" + target for name in retained for target in architectures}:
        raise ValueError("expected checked IdLess, Handle, PeerOther and PeerConns instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: IdLess image differs at {leaf:#x}")
    check_vector_entry(options.vectors_runner, os_name, isa, expected, options.nm, options.objdump)
    listing = disassembly(runner, options.objdump, isa)
    earlier = {}
    for name, verifier in retained.items():
        prior_image = bytes(model[name + "-" + isa])
        prior_leaf = linked_address(runner, options.target, len(prior_image), options.nm, verifier["LEAF"])
        if text_bytes(runner, prior_leaf, len(prior_image), options.objdump) != prior_image:
            raise ValueError(f"{runner}: {verifier['LEAF']} image differs at {prior_leaf:#x}")
        prior_calls = verifier["check_callers"](runner, options.target, isa, prior_leaf, options.nm, listing)
        if isa == "x86_64":
            verifier["check_x86"](listing, prior_leaf, len(prior_image))
        earlier[name] = dict(calls=prior_calls, image_sha256=hashlib.sha256(prior_image).hexdigest())
    result = {
        "target": options.target,
        "entry": LEAF,
        "address": leaf,
        "image_bytes": len(actual),
        "image_sha256": hashlib.sha256(actual).hexdigest(),
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "vectors_sha256": hashlib.sha256(options.vectors_runner.read_bytes()).hexdigest(),
        "earlier": earlier,
        "calls": check_callers(runner, options.target, isa, listing, leaf, len(expected), options.nm),
    }
    if isa == "x86_64":
        result["decoded_instructions"] = check_x86(listing, leaf, len(expected))
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
