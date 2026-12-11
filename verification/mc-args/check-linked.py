#!/usr/bin/env python3
"""Compare linked McArgs instructions and portable caller frames with the reviewed images."""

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
LEAF = "libp2p_mc_args"
X86 = (
    (0, 7, "mov rax, qword ptr [rdi + 0x580]"),
    (7, 3, "mov qword ptr [rsi], rax"),
    (10, 7, "mov rax, qword ptr [rdi + 0x578]"),
    (17, 3, "shl rax"),
    (20, 3, "mov qword ptr [rdx], rax"),
    (23, 7, "mov rax, qword ptr [rdi + 0x570]"),
    (30, 3, "mov qword ptr [rcx], rax"),
    (33, 7, "mov rax, qword ptr [rdi + 0x588]"),
    (40, 3, "mov qword ptr [r8], rax"),
    (43, 2, "xor eax, eax"),
    (45, 1, "ret"),
)

# Function-relative call offsets, exact stack frames and argument setup, and
# the uses of the returned values through the consumer or entry access.
CALLERS = {
    "x86_64": {
        "libp2p_mc_find": (72, 32, 43,
            "53 55 4154 4155 4156 4157 4883ec48",
            "4c89ff 488d742420 488d542428 488d4c2430 4c8d442438",
            "488b7c2420 488b742428 488b542430 488b4c2438 4c01fa 4c01ff 4989d4 4989cd 4989d8 4989e9",
            "libp2p_idx_find"),
        "libp2p_mc_drop_tail": (72, 32, 70,
            "53 55 4154 4155 4156 4157 4883ec48",
            "4c89ff 488d742420 488d542428 488d4c2430 4c8d442438",
            "488b7c2420 488b742428 488b542430 488b4c2438 4c01fa 4c01ff 4989e8",
            "libp2p_idx_del"),
        "libp2p_mc_put": (232, 192, 101,
            "53 55 4154 4155 4156 4157 4881ece8000000",
            "4c89ff 488db424c0000000 488d9424c8000000 488d8c24d0000000 4c8d8424d8000000",
            "488b9424d0000000 488b8c24d8000000 4c01fa 488b442408 480fafc1 4801d0 4889442410 4889c7 4889ce",
            None),
        "libp2p_emit_gossip": (296, 256, 205,
            "53 55 4154 4155 4156 4157 4881ec28010000",
            "4c89ff 488db42400010000 488d942408010000 488d8c2410010000 4c8d842418010000",
            "488b942410010000 488b8c2418010000 4c01fa 488b0424 480fafc1 4801d0 4883784800",
            None),
    },
    "arm64": {
        "libp2p_mc_find": (128, 96, 56,
            "a9b87bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb",
            "aa1b03e0 910183e1 9101a3e2 9101c3e3 9101e3e4",
            "a94607e0 a9470fe2 8b020362 8b000360 aa0203f5 aa0303f6 aa1303e4 aa1403e5",
            "libp2p_idx_find"),
        "libp2p_mc_drop_tail": (128, 96, 76,
            "a9b87bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb",
            "aa1b03e0 910183e1 9101a3e2 9101c3e3 9101e3e4",
            "a94607e0 a9470fe2 8b020362 8b000360 aa1403e4",
            "libp2p_idx_del"),
        "libp2p_mc_put": (288, 256, 92,
            "a9ae7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb",
            "aa1b03e0 910403e1 910423e2 910443e3 910463e4",
            "a9510fe2 8b020362 9b030b19 aa1903e0 aa0303e1",
            None),
        "libp2p_emit_gossip": (352, 320, 184,
            "a9aa7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb",
            "aa1b03e0 910503e1 910523e2 910543e3 910563e4",
            "a9550fe2 8b020362 9b030ae0 f9402409",
            None),
    },
    "riscv64": {
        "libp2p_mc_find": (144, 112, 42,
            "7175 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee",
            "8566 188c 18b0 0114 0138",
            "7546 75e6 660a 66aa 9666 9566 89b2 8a36 8726 87ca",
            "libp2p_idx_find"),
        "libp2p_mc_drop_tail": (144, 112, 58,
            "7175 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee",
            "8566 188c 18b0 0114 0138",
            "7546 75e6 660a 66aa 9666 9566 874a",
            "libp2p_idx_del"),
        "libp2p_mc_put": (304, 272, 68,
            "7169 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee",
            "8566 0a0c 0a30 1214 1238",
            "7612 76b2 9666 02db0bb3 9bb2 855e 85b6",
            None),
        "libp2p_emit_gossip": (368, 336, 116,
            "7149 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee",
            "8566 0a8c 0ab0 1294 12b8",
            "7616 76b6 9666 02da8533 9532 04853283",
            None),
    },
}

BRANCH = re.compile(r"^(callq?|bl|jal|j[a-z.]*|b[a-z.]*) (?:ra, )?(0x[0-9a-f]+)(?:\s|$)")
CALLS = {"call", "callq", "bl", "jal"}


def check_callers(runner, target, isa, leaf, size, nm, listing):
    positions = {address: index for index, (address, _, _) in enumerate(listing)}
    expected = {}
    for caller, (frame, first, offset, prologue, setup, result, consumer) in CALLERS[isa].items():
        slots = tuple(range(first, first + 32, 8))
        if first % 8 or first + 32 > frame:
            raise ValueError(f"{caller}: invalid output stack slots")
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
            raise ValueError(f"{runner}: unexpected metadata edge at {address:#x}")
        caller, frame, slots, offset, setup, result, consumer, resolved = site
        before = [row[1] for row in listing[i - len(setup):i]]
        after = [row[1] for row in listing[i + 1:i + 1 + len(result)]]
        if before != setup or after != result:
            raise ValueError(f"{runner}: {caller}+{offset:#x} has different argument or result bytes")
        if consumer:
            forward = BRANCH.match(listing[i + 1 + len(result)][2])
            if not forward or forward[1] not in CALLS or int(forward[2], 16) != resolved:
                raise ValueError(f"{runner}: {caller} does not forward the metadata to {consumer}")
        calls.append({"caller": caller, "offset": offset, "frame": frame, "slots": slots,
                      "setup": before, "result": after, "consumer": consumer})
    if expected:
        raise ValueError(f"{runner}: missing metadata call edges {sorted(expected)}")
    return calls


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "mc-args-test.o":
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
    entry = vector_address(runner, system, nm, "_test_libp2p_mc_args" if system == "macos" else "test_libp2p_mc_args")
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
        raise ValueError(f"x86 McArgs decode differs: {decoded}")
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
        raise ValueError("expected three checked McArgs instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: McArgs image differs at {leaf:#x}")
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
