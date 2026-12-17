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
        "libp2p_q_reset": (
            "a9af7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb f9400813 f90033f3 aa1b03e0 910183e1 "
            "9101a3e2 ?4 f94037e0 b40009e0 8b000360 aa0003f4 f942f360 8b000360 910183e1 ?4 aa1403e0 910183e1 cb1b0009 "
            "f9000029 f9409c0a f940900b a900ac2a f942936c cb0c0129 d28de9ca f2ba6f4a f2c0002a 9b0a7d29 d3459129 "
            "f9000c29 f9400409 f9428b6a d280d20b 9b0b2929 f9001029 8b09036a f942fd4b f943054d a907342b f942dd4b "
            "f900402b f940380a f9403c0b a9062c2a d2802e0d 9117c129 9b0d316e 9101c1ce b100057f 9a8e012e 9b0d314f "
            "9101e1ef b100055f 9a8f03ef a902bc2e f9400c09 f940300a a9042829 f9403409 b940000a a9052829 f9001c3f "
            "f9401009 d1000529 f100053f 540001c8 f9401c09 b100053f 54000160 d280170a f9429b6b 9b0a2d29 f9001c29 "
            "8b090369 f940292a f9402d2b a908ac2a f9402529 f9004c29 aa1b03e0 f9402c29 f9400c2a aa098149 d28000ea "
            "a90a2829 f9400782 ?4 a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8d17bfd d65f03c0",
            ((48, 'bl', 'libp2p_qstream_of'), (80, 'bl', 'libp2p_qreset'), (368, 'bl', 'libp2p_stream_kill')),
            ((56, 'cbz', 372), (284, 'b.hi', 340), (296, 'b.eq', 340)), 372),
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
        "libp2p_q_reset": (
            "53 55 4154 4155 4156 4157 4881ecd8000000 488b5f10 48895c2420 4c89ff 488d742420 488d542428 ?5 488b442428 "
            "4885c0 0f847f010000 4c01f8 4889c5 498bbfe0050000 4c01ff 488d742420 ?5 4889ef 488d742420 4889f8 4c29f8 "
            "488906 488b8f38010000 48894e08 488b8f20010000 48894e10 4d8b8720050000 4c29c0 48b94e6f7ad301000000 480fafc1 "
            "48c1e805 89c0 48894618 4869470890060000 49038710050000 48894620 498b8c07f8050000 48894e70 498b8c0708060000 "
            "48894e78 498b8c07b8050000 48898e80000000 4805f0050000 488b4f78 48894e68 4869d170010000 498d541070 4883f9ff "
            "480f44d0 48895628 31c0 488b4f70 48894e60 4869d170010000 498d541078 4883f9ff 480f44d0 48895630 48894638 "
            "488b4718 48894640 488b4760 48894648 488b4768 48894650 8b07 48894658 488b4720 4883e801 4883f801 7740 "
            "488b4738 4883f8ff 7436 4869c0b8000000 49038730050000 48894638 498b4c0750 48898e88000000 498b4c0758 "
            "48898e90000000 498b4c0748 48898e98000000 4c89ff 488b4658 48c1e020 480b4618 488986a0000000 "
            "48c786a800000007000000 498b5608 ?5 4881c4d8000000 415f 415e 415d 415c 5d 5b c3",
            ((39, 'call', 'libp2p_qstream_of'), (79, 'call', 'libp2p_qreset'), (436, 'call', 'libp2p_stream_kill')),
            ((52, 'je', 441), (333, 'ja', 399), (343, 'je', 399)), 441),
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
        "libp2p_q_reset": (
            "712d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 6904 f8a6 8566 188c 18b0 ?4 7566 "
            "14050363 9566 892a 5e0cb503 9566 188c ?4 854a 188c 419502b3 0055b023 13853303 0065b423 12053303 0065b823 "
            "520cb383 407282b3 001d3337 7a730313 0332 f4e30313 026282b3 02ee 0202d293 0055bc23 00853283 69000313 "
            "026282b3 510cb303 929a 0255b023 005c8333 5f833603 f9b0 60833603 fdb0 5b833603 e1d0 5f028293 567d 17000693 "
            "07853303 0665b423 00c30763 02d302b3 929e 07028293 0255b423 4281 07053303 0665b023 00c30763 02d302b3 929e "
            "07828293 0255b823 0205bc23 01853283 0455b023 06053283 0455b423 06853283 0455b823 00056283 0455bc23 "
            "02053283 12fd 4305 02536c63 03853283 02c28863 0b800313 026282b3 530cb303 929a 0255bc23 92e6 0502b303 "
            "0865b423 0582b303 0865b823 0482b303 0865bc23 8566 0585b283 0185b303 1282 0062e2b3 0a55b023 429d 0a55b423 "
            "008d3603 ?4 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6115 8082",
            ((38, 'jal', 'libp2p_qstream_of'), (60, 'jal', 'libp2p_qreset'), (366, 'jal', 'libp2p_stream_kill')),
            ((44, 'beqz', 370), (190, 'beq', 204), (218, 'beq', 232), (280, 'bltu', 336), (288, 'beq', 336)), 370),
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
