#!/usr/bin/env python3
"""Compare linked QConnOf instructions and portable caller frames with the reviewed images."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess

shared = runpy.run_path(str(Path(__file__).resolve().parents[2] / "tests/verify/wake_at_linked_image.py"))
prior = runpy.run_path(str(Path(__file__).resolve().parents[1] / "qstream-bind/check-linked.py"))
ROOT, TARGETS = shared["ROOT"], shared["TARGETS"]
linked_address = shared["linked_address"]
text_bytes = shared["text_bytes"]
disassembly = shared["disassembly"]
LEAF = "libp2p_qconn_of"
CALLERS = ("libp2p_q_closed", "libp2p_q_opened")
CALLS = {"call", "callq", "bl", "jal"}
JUMPS = {"jmp", "jmpq", "b", "j"}
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")

# Frame instruction, call, aligned output slot, and exact setup/result windows.
FRAMES = {
    "arm64": (
        (0, 'a9bc7bfd', 24, 48, 'a9bc7bfd 910003fd f9000be0 f9000fe2 f90013e3 9100c3e2', 'f9401be4 f100009f 54000200 f9400be0 8b000084', 100),
        (0, 'a9b87bfd', 184, 72, '91006021 910123e2', 'f94027e4 b4000244 f9400be0 8b000084', 264),
    ),
    "x86_64": (
        (0, '4883ec48', 24, 48, '4883ec48 48897c2410 4889542418 48894c2420 488d542430', '4c8b442430 4983f800 7444 488b7c2410 4901f8', 108),
        (0, '4881ec98000000', 236, 88, '4883c618 488d542458', '4c8b442458 4d85c0 744b 488b7c2420 4901f8', 326),
    ),
    "riscv64": (
        (0, 'fc010113', 24, 48, 'fc010113 00113423 00a13823 00c13c23 02d13023 03010613', '03013703 04070063 01013503 00a70733', 96),
        (0, 'f8010113', 180, 72, '01858593 04810613', '04813703 04070463 01013503 00a70733', 260),
    ),
}
X86 = (
    "mov rsi, qword ptr [rsi]", "mov r8d, esi", "mov r9, qword ptr [rdi + 0x518]",
    "cmp r8, r9", "jae +0x51", "mov rcx, qword ptr [rdi + 0x5d8]", "add rcx, rdi",
    "mov eax, dword ptr [rcx + 4*r8]", "cmp rax, r9", "jae +0x51",
    "imul rax, rax, 0x690", "add rax, qword ptr [rdi + 0x510]", "lea r10, [rdi + rax]",
    "cmp dword ptr [r10 + 0x4], 0x0", "je +0x51", "test qword ptr [r10 + 0x8], 0x400",
    "je +0x51", "cmp rsi, qword ptr [r10 + 0x680]", "je +0x53",
    "xor eax, eax", "mov qword ptr [rdx], rax", "xor eax, eax", "ret",
)
X86_WIDTH = (3, 3, 7, 3, 2, 7, 3, 4, 3, 2, 7, 7, 4, 5, 2, 8, 2, 7, 2, 2, 3, 2, 1)


def resolved(operation, choices, destination):
    branch = BRANCH.match(operation)
    return bool(branch and branch[1] in choices and int(branch[2], 16) == destination)


def check_callers(runner, target, isa, listing, leaf, size, nm):
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    receipts = []
    expected = set()
    for owner, frame in zip(CALLERS, FRAMES[isa]):
        frame_offset, stack, call, slot, setup, follow, miss = frame
        caller = linked_address(runner, target, miss + 1, nm, owner)
        address = caller + call
        expected.add(address)
        if listing[positions[caller + frame_offset]][1] != stack:
            raise ValueError(f"{runner}: {owner} frame allocation differs")
        at = positions[address]
        prefix, suffix = setup.split(), follow.split()
        if [raw for _, raw, _ in listing[at - len(prefix):at]] != prefix:
            raise ValueError(f"{runner}: {owner} does not pass the aligned lookup buffers")
        if not resolved(listing[at][2], CALLS, leaf):
            raise ValueError(f"{runner}: {owner} does not resolve to {LEAF}")
        if [raw for _, raw, _ in listing[at + 1:at + 1 + len(suffix)]] != suffix:
            raise ValueError(f"{runner}: {owner} does not reload and rebase a nonzero result")
        miss_index = -3
        if not resolved(listing[at + 1 + suffix.index(suffix[miss_index])][2], {"cbz", "beqz", "je", "b.eq"}, caller + miss):
            raise ValueError(f"{runner}: {owner} no-match branch differs")
        if owner == "libp2p_q_opened":
            receipts.append(dict(caller=owner, offset=call, action_offset=24, output_slot=slot))
        else:
            receipts.append(dict(caller=owner, offset=call, input="borrowed handle", output_slot=slot))
    for address, _, operation in listing:
        branch = BRANCH.match(operation)
        if branch and not leaf <= address < leaf + size:
            if leaf <= int(branch[2], 16) < leaf + size and address not in expected:
                raise ValueError(f"{runner}: unexpected {LEAF} edge at {address:#x}")
    return receipts


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "qconn-of-test.o":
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
    direct = ("_" if system == "macos" else "") + "test_libp2p_qconn_of"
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
            for mnemonic, destination in (("jae", 0x51), ("je", 0x51), ("je", 0x53)):
                if resolved(operation, {mnemonic}, leaf + destination):
                    operation = f"{mnemonic} +{destination:#x}"
                    break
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
    architectures = {"arm64", "x86_64", "riscv64"}
    if set(model) != architectures | {"qstream-bind-" + isa for isa in architectures}:
        raise ValueError("expected the checked QConnOf and QStreamBind instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: QConnOf image differs at {leaf:#x}")
    check_vector_entry(options.vectors_runner, os_name, isa, expected, options.nm, options.objdump)
    listing = disassembly(runner, options.objdump, isa)
    prior_image = bytes(model["qstream-bind-" + isa])
    prior_leaf = linked_address(runner, options.target, len(prior_image), options.nm, prior["LEAF"])
    if text_bytes(runner, prior_leaf, len(prior_image), options.objdump) != prior_image:
        raise ValueError(f"{runner}: QStreamBind image differs at {prior_leaf:#x}")
    prior_calls = prior["check_callers"](runner, options.target, isa, prior_leaf, len(prior_image), options.nm, listing)
    result = {
        "target": options.target,
        "entry": LEAF,
        "address": leaf,
        "image_bytes": len(actual),
        "image_sha256": hashlib.sha256(actual).hexdigest(),
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "vectors_sha256": hashlib.sha256(options.vectors_runner.read_bytes()).hexdigest(),
        "qstream_bind_calls": prior_calls,
        "qstream_bind_image_sha256": hashlib.sha256(prior_image).hexdigest(),
        "calls": check_callers(runner, options.target, isa, listing, leaf, len(expected), options.nm),
    }
    if isa == "x86_64":
        prior["check_x86"](listing, prior_leaf, len(prior_image))
        result["decoded_instructions"] = check_x86(listing, leaf, len(expected))
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
