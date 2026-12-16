#!/usr/bin/env python3
"""Compare linked QStreamBind instructions and portable caller frames with the reviewed images."""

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
LEAF = "libp2p_qstream_bind"
X86 = (
    (0, 3, "mov rcx, qword ptr [rsi]"),
    (3, 4, "mov rax, qword ptr [rsi + 0x8]"),
    (7, 5, "mov qword ptr [rdi + rax + 0x10], rcx"),
    (12, 2, "mov ecx, ecx"),
    (14, 7, "cmp rcx, qword ptr [rdi + 0x528]"),
    (21, 2, "jae"),
    (23, 7, "sub rax, qword ptr [rdi + 0x520]"),
    (30, 4, "shr rax, 0x4"),
    (34, 6, "imul eax, eax, 0xe9bd37a7"),
    (40, 7, "mov rdx, qword ptr [rdi + 0x5d0]"),
    (47, 3, "add rdx, rdi"),
    (50, 3, "mov dword ptr [rdx + 4*rcx], eax"),
    (53, 2, "xor eax, eax"),
    (55, 1, "ret"),
)

CALLERS = {
    "x86_64": (72, 32, (0xe2, 0x171), 0x1cf,
        "53 55 4154 4155 4156 4157 4883ec48",
        ("4c29f8 4c89642420 4889442428 4c89ff 488d742420",
         "488b442438 4885c0 7452 4c89642420 4889442428 4c89ff 488d742420"),
        "4883c448 415f 415e 415d 415c 5d 5b c3"),
    "arm64": (128, 96, (0xb0, 0x130), 0x184,
        "a9b87bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb",
        ("cb1b0289 a90627f5 aa1b03e0 910183e1", "cb1b0009 a90627f5 aa1b03e0 910183e1"),
        "a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8c87bfd d65f03c0"),
    "riscv64": (144, 112, (0x82, 0xd8), 0x112,
        "7175 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee",
        ("419902b3 f8ce fc96 8566 188c", "419502b3 f8ce fc96 8566 188c"),
        "6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6149 8082"),
}

BRANCH = re.compile(r"^(callq?|bl|jal|j[a-z.]*|b[a-z.]*) (?:ra, )?(0x[0-9a-f]+)(?:\s|$)")
CALLS = {"call", "callq", "bl", "jal"}
JUMPS = {"b", "j", "jmp", "jmpq"}


def check_callers(runner, target, isa, leaf, size, nm, listing):
    positions = {address: index for index, (address, _, _) in enumerate(listing)}
    frame, slot, offsets, epilogue, prologue, setups, restore = CALLERS[isa]
    if slot % 8 or slot + 16 > frame:
        raise ValueError("incorrect QStreamBind stack slots")
    caller = "libp2p_q_opened"
    start = linked_address(runner, target, epilogue + 4, nm, caller)
    entry_index = positions[start]
    exit_index = positions[start + epilogue]
    if [row[1] for row in listing[entry_index:entry_index + len(prologue.split())]] != prologue.split():
        raise ValueError(f"{runner}: unexpected QStreamBind caller frame")
    if [row[1] for row in listing[exit_index:exit_index + len(restore.split())]] != restore.split():
        raise ValueError(f"{runner}: unexpected QStreamBind caller epilogue")
    expected = {start + offset: setup.split() for offset, setup in zip(offsets, setups)}
    edges = []
    for index, (address, _, operation) in enumerate(listing):
        branch = BRANCH.match(operation)
        if leaf <= address < leaf + size or not branch or not leaf <= int(branch[2], 16) < leaf + size:
            continue
        setup = expected.pop(address, None)
        if setup is None or int(branch[2], 16) != leaf or branch[1] not in CALLS:
            raise ValueError(f"{runner}: unexpected QStreamBind edge at {address:#x}")
        if [row[1] for row in listing[index - len(setup):index]] != setup:
            raise ValueError(f"{runner}: unexpected QStreamBind argument setup at {address:#x}")
        follow = BRANCH.match(listing[index + 1][2])
        if not follow or follow[1] not in JUMPS or int(follow[2], 16) != start + epilogue:
            raise ValueError(f"{runner}: QStreamBind caller does not reach its epilogue")
        edges.append(dict(caller=caller, offset=address-start, frame=frame,
                          slots=[slot, slot + 8], setup=setup, epilogue=epilogue))
    if expected:
        raise ValueError(f"{runner}: missing QStreamBind call edges {sorted(expected)}")
    return edges


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "qstream-bind-test.o":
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
    entry = vector_address(runner, system, nm, "_test_qstream_bind" if system == "macos" else "test_qstream_bind")
    if text_bytes(runner, leaf, len(model), objdump) != model:
        raise ValueError(f"{runner}: vector executable has different {LEAF} bytes")
    instructions = disassembly(runner, objdump, isa, f"--start-address={entry:#x}",
                               f"--stop-address={entry + 8:#x}")
    branch = BRANCH.match(instructions[0][2]) if instructions and instructions[0][0] == entry else None
    if not branch or branch[1] not in {"b", "j", "jmp", "jmpq"} or int(branch[2], 16) != leaf:
        raise ValueError(f"{runner}: direct test must tail-branch to {LEAF}")


def check_x86(listing, leaf, size):
    decoded = []
    for address, raw, operation in listing:
        if not leaf <= address < leaf + size:
            continue
        if operation.startswith("jae "):
            branch = BRANCH.match(operation)
            if not branch or int(branch[2], 16) != leaf + 53:
                raise ValueError(f"unexpected QStreamBind conditional target: {operation}")
            operation = "jae"
        decoded.append((address - leaf, len(raw) // 2, operation))
    if tuple(decoded) != X86:
        raise ValueError(f"x86 QStreamBind decode differs: {decoded}")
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
        raise ValueError("expected three checked QStreamBind instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: QStreamBind image differs at {leaf:#x}")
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
