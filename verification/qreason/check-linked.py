#!/usr/bin/env python3
"""Compare linked QReason instructions and portable caller frames with the reviewed images."""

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
LEAF = "libp2p_qreason"
X86 = (
    (0, 3, "mov rdi, qword ptr [rdi]"),
    (3, 5, "mov eax, 0x2"),
    (8, 5, "mov edx, 0x3"),
    (13, 4, "cmp rdi, 0x6"),
    (17, 4, "cmove rax, rdx"),
    (21, 5, "mov edx, 0x4"),
    (26, 4, "cmp rdi, 0x8"),
    (30, 4, "cmove rax, rdx"),
    (34, 5, "mov edx, 0x1"),
    (39, 4, "cmp rdi, 0x4"),
    (43, 4, "cmove rax, rdx"),
    (47, 3, "mov qword ptr [rsi], rax"),
    (50, 2, "xor eax, eax"),
    (52, 1, "ret"),
)

# Local allocation, first aligned local word, function-relative call
# offset, prologue, reason field load and pointer setup, then output use.
CALLERS = {
    "x86_64": {
        "libp2p_q_dial_failed": (56, 32, 100,
            "53 55 4154 4155 4156 4157 4883ec38",
            "488b4320 4889442420 488d7c2420 488d742428",
            "4c89ff 488d742428 498b5608 498d4e10", "libp2p_conn_teardown"),
    },
    "arm64": {
        "libp2p_q_dial_failed": (112, 96, 112,
            "a9b97bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb",
            "91008260 910183e1",
            "aa1b03e0 910183e1 f9400782 91004383", "libp2p_conn_teardown"),
    },
    "riscv64": {
        "libp2p_q_dial_failed": (128, 112, 82,
            "7119 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee",
            "02048513 188c",
            "8566 188c 008d3603 010d0693", "libp2p_conn_teardown"),
    },
}

BRANCH = re.compile(r"^(callq?|bl|jal|j[a-z.]*|b[a-z.]*) (?:ra, )?(0x[0-9a-f]+)(?:\s|$)")
CALLS = {"call", "callq", "bl", "jal"}


def check_callers(runner, target, isa, leaf, size, nm, listing):
    positions = {address: index for index, (address, _, _) in enumerate(listing)}
    expected = {}
    for caller, (frame, first, offset, prologue, setup, result, consumer) in CALLERS[isa].items():
        # x86 stages the reason locally. ARM and RISC-V borrow action+32.
        # The teardown request pairs the translated reason and connection offset.
        output = first + 8 if isa == "x86_64" else first
        slots = tuple(range(first, output + 16, 8))
        if first % 8 or output + 16 > frame:
            raise ValueError(f"{caller}: invalid input and output stack slots")
        address = linked_address(runner, target, offset + 4, nm, caller)
        start = positions[address]
        prologue = prologue.split()
        if [row[1] for row in listing[start:start + len(prologue)]] != prologue:
            raise ValueError(f"{runner}: unexpected frame for {caller}")
        resolved = linked_address(runner, target, 4, nm, consumer) if consumer else None
        expected[address + offset] = (caller, frame, slots, offset, setup.split(), result.split(), consumer, resolved)
    calls = []
    for i, (address, _, operation) in enumerate(listing):
        branch = BRANCH.match(operation)
        if not branch:
            continue
        destination = int(branch[2], 16)
        if not leaf <= destination < leaf + size:
            continue
        site = expected.pop(address, None)
        if site is None or destination != leaf or branch[1] not in CALLS:
            raise ValueError(f"{runner}: unexpected QReason edge at {address:#x}")
        caller, frame, slots, offset, setup, result, consumer, resolved = site
        before = [row[1] for row in listing[i - len(setup):i]]
        after = [row[1] for row in listing[i + 1:i + 1 + len(result)]]
        if before != setup or after != result:
            raise ValueError(f"{runner}: {caller}+{offset:#x} has different argument or result bytes")
        if consumer:
            forward = BRANCH.match(listing[i + 1 + len(result)][2])
            if not forward or forward[1] not in CALLS or int(forward[2], 16) != resolved:
                raise ValueError(f"{runner}: {caller} does not reach {consumer}")
        calls.append({"caller": caller, "offset": offset, "frame": frame, "slots": slots, "output_slot": slots[-2],
                      "setup": before, "result": after, "consumer": consumer})
    if expected:
        raise ValueError(f"{runner}: missing QReason call edges {sorted(expected)}")
    return calls


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "qreason-test.o":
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
    entry = vector_address(runner, system, nm, "_test_qreason" if system == "macos" else "test_qreason")
    if text_bytes(runner, leaf, len(model), objdump) != model:
        raise ValueError(f"{runner}: vector executable has different {LEAF} bytes")
    instructions = disassembly(runner, objdump, isa, f"--start-address={entry:#x}",
                               f"--stop-address={entry + 8:#x}")
    branch = BRANCH.match(instructions[0][2]) if instructions and instructions[0][0] == entry else None
    if not branch or branch[1] not in {"b", "j", "jmp", "jmpq"} or int(branch[2], 16) != leaf:
        raise ValueError(f"{runner}: direct test must tail-branch to {LEAF}")


def check_x86(listing, leaf, size):
    decoded = []
    for address, raw, op in listing:
        if not leaf <= address < leaf + size:
            continue
        decoded.append((address - leaf, len(raw) // 2, op))
    if tuple(decoded) != X86:
        raise ValueError(f"x86 QReason decode differs: {decoded}")
    return len(decoded)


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
        raise ValueError("expected three checked QReason instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: QReason image differs at {leaf:#x}")
    check_vector_entry(options.vectors_runner, os_name, isa, expected, options.nm, options.objdump)
    listing = disassembly(runner, options.objdump, isa)
    result = {
        "target": options.target,
        "entry": LEAF,
        "address": leaf,
        "image_bytes": len(actual),
        "image_sha256": hashlib.sha256(actual).hexdigest(),
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "vectors_sha256": hashlib.sha256(options.vectors_runner.read_bytes()).hexdigest(),
        "calls": check_callers(runner, options.target, isa, leaf, len(expected), options.nm, listing),
    }
    if isa == "x86_64":
        result["decoded_instructions"] = check_x86(listing, leaf, len(expected))
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
