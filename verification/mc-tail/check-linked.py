#!/usr/bin/env python3
"""Compare linked McTail instructions and portable caller frames with the reviewed images."""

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
LEAF = "libp2p_mc_tail"
X86 = (
    (0, 7, "mov rcx, qword ptr [rdi + 0x610]"),
    (7, 7, "mov rdx, qword ptr [rdi + 0x608]"),
    (14, 7, "mov r8, qword ptr [rdi + 0x578]"),
    (21, 3, "sub rdx, rcx"),
    (24, 3, "mov rax, rdx"),
    (27, 4, "sar rax, 0x3f"),
    (31, 3, "and rax, r8"),
    (34, 3, "add rdx, rax"),
    (37, 7, "mov rax, qword ptr [rdi + 0x588]"),
    (44, 4, "imul rax, rdx"),
    (48, 7, "add rax, qword ptr [rdi + 0x570]"),
    (55, 3, "neg rcx"),
    (58, 4, "sar rcx, 0x3f"),
    (62, 3, "and rax, rcx"),
    (65, 3, "and rdx, rcx"),
    (68, 3, "mov qword ptr [rsi], rax"),
    (71, 4, "mov qword ptr [rsi + 0x8], rdx"),
    (75, 2, "xor eax, eax"),
    (77, 1, "ret"),
)

# Local allocation, aligned result slots, function-relative call offset,
# prologue, pointer setup, immediate result use, and the next consumer.
CALLERS = {
    "x86_64": {
        "libp2p_mc_put": (232, 40, 57,
            "53 55 4154 4155 4156 4157 4881ece8000000 4889fb 4889f5 4989d4 4989cd 4c890424 498b8710060000 493b8778050000 7255",
            "4c89ff 488d742428",
            "488b442428 4885c0 743e 4c01f8 488b4830 48894c2420 488b4c2428 48894c2440 498b8f78050000 4801c9 48894c2428 498b8f88050000 48894c2438 4c89ff 488d742420",
            "libp2p_mc_drop_tail"),
        "libp2p_mc_shift": (88, 40, 36,
            "53 55 4154 4155 4156 4157 4883ec58 498b9f20060000 498baf28030000",
            "4c89ff 488d742428",
            "488b442428 4885c0 744c 4c01f8 488b4840 4801e9 4839d9 773d 488b4830 48894c2420 488b4c2428 48894c2440 498b8f78050000 4801c9 48894c2428 498b8f88050000 48894c2438 4c89ff 488d742420",
            "libp2p_mc_drop_tail"),
    },
    "arm64": {
        "libp2p_mc_put": (288, 104, 72,
            "a9ae7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3 aa0103f4 aa0203f5 aa0303f6 aa0403f7 f9430b69 f942bf6a eb0a013f 54000263",
            "aa1b03e0 9101a3e1",
            "f94037e0 b40001c0 8b000360 f9401809 f90033e9 f94037e9 f90043e9 f942bf69 d37ff929 f90037e9 f942c769 f9003fe9 aa1b03e0 910183e1",
            "libp2p_mc_drop_tail"),
        "libp2p_mc_shift": (144, 104, 44,
            "a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb f9431373 f9419774",
            "aa1b03e0 9101a3e1",
            "f94037e0 b4000260 8b000360 f9402009 8b140129 eb13013f 540001c8 f9401809 f90033e9 f94037e9 f90043e9 f942bf69 d37ff929 f90037e9 f942c769 f9003fe9 aa1b03e0 910183e1",
            "libp2p_mc_drop_tail"),
    },
    "riscv64": {
        "libp2p_mc_put": (304, 120, 54,
            "7169 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 84aa 892e 89b2 8a36 8aba 610cb283 578cb303 0262e963",
            "8566 18ac",
            "7566 c115 9566 03053283 f896 72e6 e916 578cb283 0286 fc96 588cb283 e516 8566 188c",
            "libp2p_mc_drop_tail"),
        "libp2p_mc_shift": (160, 120, 40,
            "7135 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 620cb483 328cb903",
            "8566 18ac",
            "7566 c905 9566 04053283 92ca 0254e363 03053283 f896 72e6 e916 578cb283 0286 fc96 588cb283 e516 8566 188c",
            "libp2p_mc_drop_tail"),
    },
}

BRANCH = re.compile(r"^(callq?|bl|jal|j[a-z.]*|b[a-z.]*) (?:ra, )?(0x[0-9a-f]+)(?:\s|$)")
CALLS = {"call", "callq", "bl", "jal"}


def check_callers(runner, target, isa, leaf, size, nm, listing):
    positions = {address: index for index, (address, _, _) in enumerate(listing)}
    expected = {}
    for caller, (frame, first, offset, prologue, setup, result, consumer) in CALLERS[isa].items():
        slots = tuple(range(first, first + 16, 8))
        if first % 8 or first + 16 > frame:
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
            raise ValueError(f"{runner}: unexpected McTail edge at {address:#x}")
        caller, frame, slots, offset, setup, result, consumer, resolved = site
        before = [row[1] for row in listing[i - len(setup):i]]
        after = [row[1] for row in listing[i + 1:i + 1 + len(result)]]
        if before != setup or after != result:
            raise ValueError(f"{runner}: {caller}+{offset:#x} has different argument or result bytes")
        if consumer:
            forward = BRANCH.match(listing[i + 1 + len(result)][2])
            if not forward or forward[1] not in CALLS or int(forward[2], 16) != resolved:
                raise ValueError(f"{runner}: {caller} does not reach {consumer}")
        calls.append({"caller": caller, "offset": offset, "frame": frame, "slots": slots,
                      "setup": before, "result": after, "consumer": consumer})
    if expected:
        raise ValueError(f"{runner}: missing McTail call edges {sorted(expected)}")
    return calls


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "mc-tail-test.o":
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
    entry = vector_address(runner, system, nm, "_test_libp2p_mc_tail" if system == "macos" else "test_libp2p_mc_tail")
    if text_bytes(runner, leaf, len(model), objdump) != model:
        raise ValueError(f"{runner}: vector executable has different {LEAF} bytes")
    instructions = disassembly(runner, objdump, isa, f"--start-address={entry:#x}",
                               f"--stop-address={entry + 8:#x}")
    branch = BRANCH.match(instructions[0][2]) if instructions and instructions[0][0] == entry else None
    if not branch or branch[1] not in {"b", "j", "jmp", "jmpq"} or int(branch[2], 16) != leaf:
        raise ValueError(f"{runner}: direct test must tail-branch to {LEAF}")


def verify_vector_callers(runner, system, isa, nm, objdump):
    for suffix in ("find", "put", "drop_tail", "shift"):
        caller = "test_mc_" + suffix
        if system == "macos":
            caller = "_" + caller
        entry = vector_address(runner, system, nm, caller)
        names = ["libp2p_mc_" + suffix]
        if suffix == "drop_tail":
            names = ["libp2p_mc_tail", "libp2p_mc_drop_tail"]
        if suffix == "find":
            # FIND_CACHE prepares an aligned request, hashes its staged key and
            # converts the offset returned by the lookup into a test pointer.
            names = ["libp2p_mc_args", "libp2p_hash", "libp2p_mc_find"]
        expected = [vector_address(runner, system, nm, name) for name in names]
        instructions = disassembly(runner, objdump, isa, f"--start-address={entry:#x}",
                                   f"--stop-address={entry + 224:#x}")
        calls = []
        for _, _, instruction in instructions:
            if instruction.split()[0] in {"ret", "retq"}:
                break
            branch = BRANCH.match(instruction)
            if branch and branch[1] in CALLS:
                calls.append(int(branch[2], 16))
        else:
            raise ValueError(f"{runner}: {caller} has no return")
        if calls != expected:
            raise ValueError(f"{runner}: {caller} must call {names} in order")


def check_x86(listing, leaf, size):
    decoded = []
    for address, raw, op in listing:
        if not leaf <= address < leaf + size:
            continue
        decoded.append((address - leaf, len(raw) // 2, op))
    if tuple(decoded) != X86:
        raise ValueError(f"x86 McTail decode differs: {decoded}")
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
        raise ValueError("expected three checked McTail instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: McTail image differs at {leaf:#x}")
    check_vector_entry(options.vectors_runner, os_name, isa, expected, options.nm, options.objdump)
    verify_vector_callers(options.vectors_runner, os_name, isa, options.nm, options.objdump)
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
