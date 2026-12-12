#!/usr/bin/env python3
"""Compare linked QConnBind instructions and portable caller frames with the reviewed images."""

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
LEAF = "libp2p_qconn_bind"
CALLER = "libp2p_q_connected"
CALLS = {"call", "callq", "bl", "jal"}
JUMPS = {"jmp", "jmpq", "b", "j"}
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")

# Prologue and call window relative to the real connection handler. The caller
# supplies the full action handle and slot pointer minus State in two aligned
# stack words, passes the State and buffer addresses, and uses no result value.
FRAMES = {
    "arm64": (0, "a9b07bfd", 0x19c, 96,
              "f9400a69 cb1b028a a9062be9 aa1b03e0 910183e1", "91188280"),
    "x86_64": (0xA, "4881ecc8000000", 0x1bc, 40,
               "488b4310 4889e9 4c29f9 4889442428 48894c2430 4c89ff 488d742428",
               "488dbd20060000"),
    "riscv64": (0, "716d", 0x106, 112,
                "0104b283 41990333 f896 fc9a 8566 188c", "62090513"),
}
X86 = (
    "mov rcx, qword ptr [rsi]", "mov rax, qword ptr [rsi + 0x8]",
    "mov qword ptr [rdi + rax + 0x680], rcx", "mov ecx, ecx",
    "cmp rcx, qword ptr [rdi + 0x518]", "jae +0x38",
    "sub rax, qword ptr [rdi + 0x510]", "shr rax, 0x4",
    "imul eax, eax, 0xd8fd8fd9", "mov rdx, qword ptr [rdi + 0x5d8]",
    "add rdx, rdi", "mov dword ptr [rdx + 4*rcx], eax", "xor eax, eax", "ret",
)
X86_WIDTH = (3, 4, 8, 2, 7, 2, 7, 4, 6, 7, 3, 3, 2, 1)


def resolved(operation, choices, destination):
    branch = BRANCH.match(operation)
    return bool(branch and branch[1] in choices and int(branch[2], 16) == destination)


def check_caller(runner, isa, listing, leaf, size, caller):
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    prologue_offset, prologue, call_offset, binding_offset, setup, next_word = FRAMES[isa]
    if listing[positions[caller + prologue_offset]][1] != prologue:
        raise ValueError(f"{runner}: {CALLER} frame allocation differs")
    at = positions[caller + call_offset]
    sequence = setup.split()
    if [raw for _, raw, _ in listing[at - len(sequence):at]] != sequence:
        raise ValueError(f"{runner}: {CALLER} does not pass its aligned handle and slot buffer")
    if not resolved(listing[at][2], CALLS, leaf) or listing[at + 1][1] != next_word:
        raise ValueError(f"{runner}: {CALLER} does not call {LEAF} and continue as reviewed")
    for address, _, operation in listing:
        branch = BRANCH.match(operation)
        if not branch or leaf <= address < leaf + size:
            continue
        if leaf <= int(branch[2], 16) < leaf + size and address != caller + call_offset:
            raise ValueError(f"{runner}: unexpected {LEAF} edge at {address:#x}")
    return [{"caller": CALLER, "offset": call_offset, "binding_offset": binding_offset}]


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "qconn-bind-test.o":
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
    direct = ("_" if system == "macos" else "") + "test_libp2p_qconn_bind"
    entry = vector_address(runner, system, nm, direct)
    if text_bytes(runner, leaf, len(model), objdump) != model:
        raise ValueError(f"{runner}: vector executable has different {LEAF} bytes")
    listing = disassembly(runner, objdump, isa)
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    if not resolved(listing[positions[entry]][2], JUMPS, leaf):
        raise ValueError(f"{runner}: direct test must tail-branch to {LEAF}")


def check_x86(listing, leaf, size):
    rows = []
    for address, raw, operation in listing:
        if leaf <= address < leaf + size:
            if resolved(operation, {"jae"}, leaf + 0x38):
                operation = "jae +0x38"
            operation = operation.replace("-0x27027027", "0xd8fd8fd9")
            rows.append((len(raw) // 2, operation))
    if rows != list(zip(X86_WIDTH, X86)):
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
    if set(model) != {"arm64", "x86_64", "riscv64"}:
        raise ValueError("expected three checked QConnBind instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: QConnBind image differs at {leaf:#x}")
    check_vector_entry(options.vectors_runner, os_name, isa, expected, options.nm, options.objdump)
    listing = disassembly(runner, options.objdump, isa)
    caller = linked_address(runner, options.target, 4, options.nm, CALLER)
    result = {
        "target": options.target,
        "entry": LEAF,
        "address": leaf,
        "image_bytes": len(actual),
        "image_sha256": hashlib.sha256(actual).hexdigest(),
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "vectors_sha256": hashlib.sha256(options.vectors_runner.read_bytes()).hexdigest(),
        "calls": check_caller(runner, isa, listing, leaf, len(expected), caller),
    }
    if isa == "x86_64":
        result["decoded_instructions"] = check_x86(listing, leaf, len(expected))
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
