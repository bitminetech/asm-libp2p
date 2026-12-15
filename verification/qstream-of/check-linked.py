#!/usr/bin/env python3
"""Compare linked QStreamOf instructions and portable caller frames with the reviewed images."""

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
LEAF = "libp2p_qstream_of"
X86 = (
    (0, 3, "mov r8, qword ptr [rsi]"),
    (3, 3, "mov ecx, r8d"),
    (6, 7, "mov r9, qword ptr [rdi + 0x528]"),
    (13, 3, "cmp rcx, r9"),
    (16, 2, "jae"),
    (18, 7, "mov rsi, qword ptr [rdi + 0x5d0]"),
    (25, 3, "add rsi, rdi"),
    (28, 3, "mov eax, dword ptr [rsi + 4*rcx]"),
    (31, 3, "cmp rax, r9"),
    (34, 2, "jae"),
    (36, 7, "imul rax, rax, 0x170"),
    (43, 7, "add rax, qword ptr [rdi + 0x520]"),
    (50, 5, "cmp dword ptr [rdi + rax + 0x4], 0x0"),
    (55, 2, "je"),
    (57, 5, "cmp r8, qword ptr [rdi + rax + 0x10]"),
    (62, 2, "je"),
    (64, 2, "xor eax, eax"),
    (66, 3, "mov qword ptr [rdx], rax"),
    (69, 2, "xor eax, eax"),
    (71, 1, "ret"),
)

CALLERS = {
    "arm64": {
        "libp2p_q_data": (
            "a9b97bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3 f9400a60 f90033e0 aa1b03e0 910183e1 "
            "9101a3e2 ?4 f94037e0 b40000a0 8b000360 91008261 f9400e62 ?4 a94573fb a9446bf9 a94363f7 a9425bf5 "
            "a94153f3 a8c77bfd d65f03c0",
             ((52, 'bl', 'libp2p_qstream_of'), (76, 'bl', 'libp2p_stream_data')), ((60, 'cbz', 80),), 80),
        "libp2p_q_fin": (
            "a9b97bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb f9400800 f90033e0 aa1b03e0 910183e1 9101a3e2 ?4 f94037e0 b4000160 8b000373 f90033e0 aa1b03e0 910183e1 9101a3e2 ?4 aa1303e0 f9400781 9101a3e2 ?4 a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8c77bfd d65f03c0",
            ((48, 'bl', 'libp2p_qstream_of'), (80, 'bl', 'libp2p_stream_handle'), (96, 'bl', 'libp2p_stream_remote_fin')),
            ((56, 'cbz', 100),), 100),
        "libp2p_q_reset": (
            "a9b97bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb f9400813 f90033f3 aa1b03e0 910183e1 "
            "9101a3e2 ?4 f94037e0 b4000140 8b000360 aa0003f4 f942f360 8b000360 910183e1 ?4 aa1403e0 d28000e1 ?4 "
            "a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8c77bfd d65f03c0",
             ((48, 'bl', 'libp2p_qstream_of'), (80, 'bl', 'libp2p_qreset'), (92, 'bl', 'libp2p_stream_kill')), ((56, 'cbz', 96),), 96),
        "libp2p_q_acked": (
            "a9b97bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3 aa0103f4 f9400260 f90033e0 aa1403e0 "
            "910183e1 9101a3e2 ?4 f94037e0 b4000100 8b000280 f940b409 f940066a eb09015f 9a89314a cb0a0129 f900b409 "
            "d2800000 a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8c77bfd d65f03c0",
             ((56, 'bl', 'libp2p_qstream_of'),), ((64, 'cbz', 96),), 96),
    },
    "x86_64": {
        "libp2p_q_data": (
            "53 55 4154 4155 4156 4157 4883ec38 4889fb 488b7b10 48897c2420 4c89ff 488d742420 "
            "488d542428 ?5 488b442428 4885c0 7413 4c01f8 4889c7 488d7320 488b5318 ?5 4883c438 415f "
            "415e 415d 415c 5d 5b c3",
             ((39, 'call', 'libp2p_qstream_of'), (68, 'call', 'libp2p_stream_data')), ((52, 'je', 73),), 73),
        "libp2p_q_fin": (
            "53 55 4154 4155 4156 4157 4883ec38 488b7f10 48897c2420 4c89ff 488d742420 488d542428 ?5 488b442428 4885c0 742c 498d1c07 4889442420 4c89ff 488d742420 488d542428 ?5 4889df 498b7608 488d542428 ?5 4883c438 415f 415e 415d 415c 5d 5b c3",
            ((36, 'call', 'libp2p_qstream_of'), (73, 'call', 'libp2p_stream_handle'), (90, 'call', 'libp2p_stream_remote_fin')),
            ((49, 'je', 95),), 95),
        "libp2p_q_reset": (
            "53 55 4154 4155 4156 4157 4883ec38 488b5f10 48895c2420 4c89ff 488d742420 488d542428 ?5 488b442428 4885c0 "
            "7427 4c01f8 4889c5 498bbfe0050000 4c01ff 488d742420 ?5 4889ef be07000000 ?5 4883c438 415f 415e 415d 415c "
            "5d 5b c3",
             ((36, 'call', 'libp2p_qstream_of'), (72, 'call', 'libp2p_qreset'), (85, 'call', 'libp2p_stream_kill')), ((49, 'je', 90),), 90),
        "libp2p_q_acked": (
            "53 55 4154 4155 4156 4157 4883ec38 4889fb 4989f4 488b3b 48897c2420 4c89e7 488d742420 488d542428 ?5 "
            "488b442428 4885c0 741f 4c01e0 488b8868010000 488b5308 4839ca 480f47d1 4829d1 48898868010000 31c0 4883c438 "
            "415f 415e 415d 415c 5d 5b c3",
             ((41, 'call', 'libp2p_qstream_of'),), ((54, 'je', 87),), 87),
    },
    "riscv64": {
        "libp2p_q_data": (
            "7119 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 "
            "ecea f0ee 84aa 6888 f8aa 8566 188c 18b0 ?4 7566 c519 9566 "
            "02048593 6c90 ?4 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 "
            "6c26 6cc6 6d66 7d86 6109 8082",
             ((40, 'jal', 'libp2p_qstream_of'), (56, 'jal', 'libp2p_stream_data')), ((46, 'beqz', 60),), 60),
        "libp2p_q_fin": (
            "7119 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 6908 f8aa 8566 188c 18b0 ?4 7566 cd19 00ac84b3 f8aa 8566 188c 18b0 ?4 8526 008d3583 18b0 ?4 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6109 8082",
            ((38, 'jal', 'libp2p_qstream_of'), (58, 'jal', 'libp2p_stream_handle'), (70, 'jal', 'libp2p_stream_remote_fin')),
            ((44, 'beqz', 74),), 74),
        "libp2p_q_reset": (
            "7119 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 6904 f8a6 8566 188c 18b0 ?4 7566 "
            "cd09 9566 892a 5e0cb503 9566 188c ?4 854a 459d ?4 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 "
            "6d66 7d86 6109 8082",
             ((38, 'jal', 'libp2p_qstream_of'), (58, 'jal', 'libp2p_qreset'), (66, 'jal', 'libp2p_stream_kill')), ((44, 'beqz', 70),), 70),
        "libp2p_q_acked": (
            "7119 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 84aa 892e 6088 f8aa 854a 188c 18b0 ?4 "
            "7566 cd19 954a 16853283 0084b303 0062b3b3 406282b3 13fd 0072f2b3 16553423 4501 6082 6422 64c2 6962 7982 "
            "7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6109 8082",
             ((42, 'jal', 'libp2p_qstream_of'),), ((48, 'beqz', 78),), 78),
    },
}

BRANCH = re.compile(r"^(callq?|bl|jal|j[a-z.]*|b[a-z.]*) (?:ra, )?(0x[0-9a-f]+)(?:\s|$)")
CALLS = {"call", "callq", "bl", "jal"}
FRAMES = {"arm64": (112, 96), "x86_64": (56, 32), "riscv64": (128, 112)}
LOCAL = re.compile(r"^([a-z.]+) (?:.*?, )?(0x[0-9a-f]+)(?:\s|$)")


def check_callers(runner, target, isa, leaf, size, nm, listing):
    positions = {address: index for index, (address, _, _) in enumerate(listing)}
    frame, slot = FRAMES[isa]
    expected = {}
    linked = {LEAF: leaf}
    evidence = []
    for caller, (encoding, edges, local, epilogue) in CALLERS[isa].items():
        encodings = encoding.split()
        length = sum(int(code[1:]) if code.startswith("?") else len(code) // 2 for code in encodings)
        start = linked_address(runner, target, length, nm, caller)
        first = positions[start]
        rows = listing[first:first + len(encodings)]
        if len(rows) != len(encodings):
            raise ValueError(f"{runner}: {caller} disassembly is incomplete")
        for row, pinned in zip(rows, encodings):
            if pinned.startswith("?"):
                matches = len(row[1]) == int(pinned[1:]) * 2
            else:
                matches = row[1] == pinned
            if not matches:
                raise ValueError(f"{runner}: {caller}+{row[0]-start:#x}: expected {pinned}, got {row[1]}")
        for offset, operation, destination in local:
            actual = LOCAL.match(listing[positions[start + offset]][2])
            if not actual or actual[1] != operation or int(actual[2], 16) != start + destination:
                raise ValueError(f"{runner}: {caller}+{offset:#x}: wrong local branch")
        resolved = []
        for offset, operation, destination in edges:
            if destination not in linked:
                linked[destination] = linked_address(runner, target, 1, nm, destination)
            branch = BRANCH.match(listing[positions[start + offset]][2])
            if not branch or branch[1].rstrip("q") != operation or int(branch[2], 16) != linked[destination]:
                raise ValueError(f"{runner}: {caller}+{offset:#x}: expected call to {destination}")
            if destination == LEAF:
                expected[start + offset] = caller
            resolved.append(dict(offset=offset, destination=destination))
        evidence.append(dict(caller=caller, offset=resolved[0]["offset"], frame=frame,
                             slots=[slot, slot + 8], epilogue=epilogue, edges=resolved))
    for address, _, operation in listing:
        if leaf <= address < leaf + size:
            continue
        branch = LOCAL.match(operation)
        if branch and branch[1].startswith(("b", "j", "call")) and leaf <= int(branch[2], 16) < leaf + size:
            if expected.pop(address, None) is None:
                raise ValueError(f"{runner}: unexpected QStreamOf edge at {address:#x}")
    if expected:
        raise ValueError(f"{runner}: missing QStreamOf call edges {sorted(expected)}")
    return evidence

def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "qstream-of-test.o":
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
    entry = vector_address(runner, system, nm, "_test_qstream_of" if system == "macos" else "test_qstream_of")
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
        if operation.startswith(("jae ", "je ")):
            destination = {16: 64, 34: 64, 55: 64, 62: 66}[address - leaf]
            branch = BRANCH.match(operation)
            if not branch or int(branch[2], 16) != leaf + destination:
                raise ValueError(f"unexpected QStreamOf conditional target: {operation}")
            operation = branch[1]
        decoded.append((address - leaf, len(raw) // 2, operation))
    if tuple(decoded) != X86:
        raise ValueError(f"x86 QStreamOf decode differs: {decoded}")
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
        raise ValueError("expected three checked QStreamOf instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: QStreamOf image differs at {leaf:#x}")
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
