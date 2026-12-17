#!/usr/bin/env python3
"""Check the linked protobuf field reader and its thirteen caller sites."""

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
call_target = runpy.run_path(str(ROOT / "verification/mplex-header/check-linked.py"))["call_target"]
ENTRY = "libp2p_pb_next"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 91, "x86_64": 91, "riscv64": 85}

CALLS = {
    "arm64": [
        ("libp2p_noise_payload", "a9b67bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 84,
         "aa1403e0 aa1503e1 eb000022 9a9f2042 92400803 927df000 9101c3e1 a9000823",
         "9101c3e6 a94004c0 a9410cc2 a94214c4 8b1400a5 f100085f 8b140066 9a8300c3"),
        ("libp2p_noise_payload", "a9b67bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 244,
         "aa1403e0 aa1503e1 eb000022 9a9f2042 92400803 927df000 9101c3e1 a9000823",
         "9101c3e6 a94004c0 a9410cc2 a94214c4 8b1400a5 f100085f 8b140066 9a8300c3"),
        ("libp2p_rpc_control", "a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 72,
         "aa1403e0 aa1503e1 eb000022 9a9f2042 92400803 927df000 910183e1 a9000823",
         "910183e6 a94004c0 a9410cc2 a94214c4 8b1400a5 f100085f 8b140066 9a8300c3"),
        ("libp2p_rpc_handle", "a9b57bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 152,
         "aa1403e0 aa1503e1 eb000022 9a9f2042 92400803 927df000 910203e1 a9000823",
         "910203e6 a94004c0 a9410cc2 a94214c4 8b1400a5 f100085f 8b140066 9a8300c3"),
        ("libp2p_field_bytes", "a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 72,
         "aa1303e0 aa1403e1 eb000022 9a9f2042 92400803 927df000 910183e1 a9000823",
         "910183e6 a94004c0 a9410cc2 a94214c4 8b1300a5 f100085f 8b130066 9a8300c3"),
        ("libp2p_rpc_sub", "a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10983ff", 88,
         "aa1403e0 aa1503e1 eb000022 9a9f2042 92400803 927df000 910b03e1 a9000823",
         "910b03e6 a94004c0 a9410cc2 a94214c4 8b1400a5 f100085f 8b140066 9a8300c3"),
        ("libp2p_rpc_msg", "a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10a03ff", 92,
         "aa1403e0 aa1503e1 eb000022 9a9f2042 92400803 927df000 910b83e1 a9000823",
         "910b83e6 a94004c0 a9410cc2 a94214c4 8b1400a5 f100085f 8b140066 9a8300c3"),
        ("libp2p_ctl_extensions", "a9b57bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 160,
         "aa1403e0 aa1503e1 eb000022 9a9f2042 92400803 927df000 910203e1 a9000823",
         "910203e6 a94004c0 a9410cc2 a94214c4 8b1400a5 f100085f 8b140066 9a8300c3"),
        ("libp2p_rpc_partial", "a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10a83ff", 156,
         "aa1403e0 aa1503e1 eb000022 9a9f2042 92400803 927df000 910c03e1 a9000823",
         "910c03e6 a94004c0 a9410cc2 a94214c4 8b1400a5 f100085f 8b140066 9a8300c3"),
        ("libp2p_ctl_prune", "a9a27bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 80,
         "aa1403e0 aa1503e1 eb000022 9a9f2042 92400803 927df000 9106c3e1 a9000823",
         "9106c3e6 a94004c0 a9410cc2 a94214c4 8b1400a5 f100085f 8b140066 9a8300c3"),
        ("libp2p_ctl_ihave", "a9a17bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 380,
         "aa1403e0 aa1503e1 eb000022 9a9f2042 92400803 927df000 910703e1 a9000823",
         "910703e6 a94004c0 a9410cc2 a94214c4 8b1400a5 f100085f 8b140066 9a8300c3"),
        ("libp2p_ctl_iwant", "a9b17bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 132,
         "aa1403e0 aa1503e1 eb000022 9a9f2042 92400803 927df000 910303e1 a9000823",
         "910303e6 a94004c0 a9410cc2 a94214c4 8b1400a5 f100085f 8b140066 9a8300c3"),
        ("libp2p_ctl_idontwant", "a9ab7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 192,
         "aa1403e0 aa1503e1 eb000022 9a9f2042 92400803 927df000 910483e1 a9000823",
         "910483e6 a94004c0 a9410cc2 a94214c4 8b1400a5 f100085f 8b140066 9a8300c3"),
    ],
    "x86_64": [
        ("libp2p_noise_payload", "53 55 4154 4155 4156 4157 4883ec68", 85,
         "4889ef 4c89e6 31c0 4829fe 480f42f0 4889fa 4883e207 4883e7f8 4889542430 4889742438 488d742430",
         "488b442430 488b542438 488b4c2440 488b742448 488b7c2450 4c8b442458 4901e8 4883f902 4c8d0c2e 490f44f1"),
        ("libp2p_noise_payload", "53 55 4154 4155 4156 4157 4883ec68", 306,
         "4889ef 4c89e6 31c0 4829fe 480f42f0 4889fa 4883e207 4883e7f8 4889542430 4889742438 488d742430",
         "488b442430 488b542438 488b4c2440 488b742448 488b7c2450 4c8b442458 4901e8 4883f902 4c8d0c2e 490f44f1"),
        ("libp2p_rpc_control", "53 55 4154 4155 4156 4157 4883ec58", 65,
         "4889ef 4c89e6 31c0 4829fe 480f42f0 4889fa 4883e207 4883e7f8 4889542420 4889742428 488d742420",
         "488b442420 488b542428 488b4c2430 488b742438 488b7c2440 4c8b442448 4901e8 4883f902 4c8d0c2e 490f44f1"),
        ("libp2p_rpc_handle", "53 55 4154 4155 4156 4157 4883ec78", 170,
         "4889ef 4c89e6 31c0 4829fe 480f42f0 4889fa 4883e207 4883e7f8 4889542440 4889742448 488d742440",
         "488b442440 488b542448 488b4c2450 488b742458 488b7c2460 4c8b442468 4901e8 4883f902 4c8d0c2e 490f44f1"),
        ("libp2p_field_bytes", "53 55 4154 4155 4156 4157 4883ec58", 64,
         "4889df 4889ee 31c0 4829fe 480f42f0 4889fa 4883e207 4883e7f8 4889542420 4889742428 488d742420",
         "488b442420 488b542428 488b4c2430 488b742438 488b7c2440 4c8b442448 4901d8 4883f902 4c8d0c1e 490f44f1"),
        ("libp2p_rpc_sub", "53 55 4154 4155 4156 4157 4881ec78020000", 97,
         "4889ef 4c89e6 31c0 4829fe 480f42f0 4889fa 4883e207 4883e7f8 4889942440020000 4889b42448020000 488db42440020000",
         "488b842440020000 488b942448020000 488b8c2450020000 488bb42458020000 488bbc2460020000 4c8b842468020000 4901e8 4883f902 4c8d0c2e 490f44f1"),
        ("libp2p_rpc_msg", "53 55 4154 4155 4156 4157 4881ec78020000", 106,
         "4889ef 4c89e6 31c0 4829fe 480f42f0 4889fa 4883e207 4883e7f8 4889942440020000 4889b42448020000 488db42440020000",
         "488b842440020000 488b942448020000 488b8c2450020000 488bb42458020000 488bbc2460020000 4c8b842468020000 4901e8 4883f902 4c8d0c2e 490f44f1"),
        ("libp2p_ctl_extensions", "53 55 4154 4155 4156 4157 4883ec78", 174,
         "4889ef 4c89e6 31c0 4829fe 480f42f0 4889fa 4883e207 4883e7f8 4889542440 4889742448 488d742440",
         "488b442440 488b542448 488b4c2450 488b742458 488b7c2460 4c8b442468 4901e8 4883f902 4c8d0c2e 490f44f1"),
        ("libp2p_rpc_partial", "53 55 4154 4155 4156 4157 4881ec98020000", 230,
         "4889ef 4c89e6 31c0 4829fe 480f42f0 4889fa 4883e207 4883e7f8 4889942460020000 4889b42468020000 488db42460020000",
         "488b842460020000 488b942468020000 488b8c2470020000 488bb42478020000 488bbc2480020000 4c8b842488020000 4901e8 4883f902 4c8d0c2e 490f44f1"),
        ("libp2p_ctl_prune", "53 55 4154 4155 4156 4157 4881eca8010000", 92,
         "4889ef 4c89e6 31c0 4829fe 480f42f0 4889fa 4883e207 4883e7f8 4889942470010000 4889b42478010000 488db42470010000",
         "488b842470010000 488b942478010000 488b8c2480010000 488bb42488010000 488bbc2490010000 4c8b842498010000 4901e8 4883f902 4c8d0c2e 490f44f1"),
        ("libp2p_ctl_ihave", "53 55 4154 4155 4156 4157 4881ecb8010000", 434,
         "4889ef 4c89e6 31c0 4829fe 480f42f0 4889fa 4883e207 4883e7f8 4889942480010000 4889b42488010000 488db42480010000",
         "488b842480010000 488b942488010000 488b8c2490010000 488bb42498010000 488bbc24a0010000 4c8b8424a8010000 4901e8 4883f902 4c8d0c2e 490f44f1"),
        ("libp2p_ctl_iwant", "53 55 4154 4155 4156 4157 4881ecb8000000", 163,
         "4889ef 4c89e6 31c0 4829fe 480f42f0 4889fa 4883e207 4883e7f8 4889942480000000 4889b42488000000 488db42480000000",
         "488b842480000000 488b942488000000 488b8c2490000000 488bb42498000000 488bbc24a0000000 4c8b8424a8000000 4901e8 4883f902 4c8d0c2e 490f44f1"),
        ("libp2p_ctl_idontwant", "53 55 4154 4155 4156 4157 4881ec18010000", 248,
         "4889ef 4c89e6 31c0 4829fe 480f42f0 4889fa 4883e207 4883e7f8 48899424e0000000 4889b424e8000000 488db424e0000000",
         "488b8424e0000000 488b9424e8000000 488b8c24f0000000 488bb424f8000000 488bbc2400010000 4c8b842408010000 4901e8 4883f902 4c8d0c2e 490f44f1"),
    ],
    "riscv64": [
        ("libp2p_noise_payload", "7171 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 70,
         "854a 85ce 00a5b2b3 12fd 8d89 0055f5b3 00757613 9961 e132 e52e 010c",
         "650a 65aa 664a 66ea 770a 77aa 97ca 4289 00561363 96ca"),
        ("libp2p_noise_payload", "7171 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 184,
         "854a 85ce 00a5b2b3 12fd 8d89 0055f5b3 00757613 9961 e132 e52e 010c",
         "650a 65aa 664a 66ea 770a 77aa 97ca 4289 00561363 96ca"),
        ("libp2p_rpc_control", "7135 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 64,
         "854a 85ce 00a5b2b3 12fd 8d89 0055f5b3 00757613 9961 f8b2 fcae 188c",
         "7546 75e6 660a 66aa 674a 67ea 97ca 4289 00561363 96ca"),
        ("libp2p_rpc_handle", "7131 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 118,
         "854a 85ce 00a5b2b3 12fd 8d89 0055f5b3 00757613 9961 e932 ed2e 090c",
         "654a 65ea 760a 76aa 774a 77ea 97ca 4289 00561363 96ca"),
        ("libp2p_field_bytes", "7135 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 62,
         "8526 85ca 00a5b2b3 12fd 8d89 0055f5b3 00757613 9961 f8b2 fcae 188c",
         "7546 75e6 660a 66aa 674a 67ea 97a6 4289 00561363 96a6"),
        ("libp2p_rpc_sub", "d4010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 76,
         "854a 85ce 00a5b2b3 12fd 8d89 0055f5b3 00757613 9961 28c13823 28b13c23 0d0c",
         "29013503 29813583 2a013603 2a813683 2b013703 2b813783 97ca 4289 00561363 96ca"),
        ("libp2p_rpc_msg", "d4010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 78,
         "854a 85ce 00a5b2b3 12fd 8d89 0055f5b3 00757613 9961 28c13823 28b13c23 0d0c",
         "29013503 29813583 2a013603 2a813683 2b013703 2b813783 97ca 4289 00561363 96ca"),
        ("libp2p_ctl_extensions", "7131 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 130,
         "854a 85ce 00a5b2b3 12fd 8d89 0055f5b3 00757613 9961 e932 ed2e 090c",
         "654a 65ea 760a 76aa 774a 77ea 97ca 4289 00561363 96ca"),
        ("libp2p_rpc_partial", "d2010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 126,
         "854a 85ce 00a5b2b3 12fd 8d89 0055f5b3 00757613 9961 2ac13823 2ab13c23 1d0c",
         "2b013503 2b813583 2c013603 2c813683 2d013703 2d813783 97ca 4289 00561363 96ca"),
        ("libp2p_ctl_prune", "7141 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 70,
         "854a 85ce 00a5b2b3 12fd 8d89 0055f5b3 00757613 9961 e3b2 e7ae 038c",
         "651e 65be 665e 66fe 771e 77be 97ca 4289 00561363 96ca"),
        ("libp2p_ctl_ihave", "7101 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 284,
         "854a 85ce 00a5b2b3 12fd 8d89 0055f5b3 00757613 9961 ebb2 efae 0b8c",
         "655e 65fe 761e 76be 775e 77fe 97ca 4289 00561363 96ca"),
        ("libp2p_ctl_iwant", "7111 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 104,
         "854a 85ce 00a5b2b3 12fd 8d89 0055f5b3 00757613 9961 e9b2 edae 098c",
         "654e 65ee 760e 76ae 774e 77ee 97ca 4289 00561363 96ca"),
        ("libp2p_ctl_idontwant", "710d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 142,
         "854a 85ce 00a5b2b3 12fd 8d89 0055f5b3 00757613 9961 fa32 fe2e 1a0c",
         "7552 75f2 6616 66b6 6756 67f6 97ca 4289 00561363 96ca"),
    ],
}


def caller_edge(runner, target, isa, leaf, length, nm, listing, objdump):
    indices = {address: index for index, (address, _, _) in enumerate(listing)}
    expected = {}
    for symbol, frame, offset, setup, after in CALLS[isa]:
        caller = linked_address(runner, target, 1, nm, symbol)
        prefix, args, suffix = frame.split(), setup.split(), after.split()
        # Mach-O may place literal data before a local x86 function. Decode its
        # frame from the linker-provided entry, independently of linear sweep.
        prologue = disassembly(runner, objdump, isa, f"--start-address={caller:#x}",
                               f"--stop-address={caller + offset:#x}")
        site = indices[caller + offset]
        expected[caller + offset] = (symbol, offset, setup, after)
        if ([raw for _, raw, _ in prologue[:len(prefix)]] != prefix
                or [raw for _, raw, _ in listing[site - len(args):site]] != args
                or [raw for _, raw, _ in listing[site + 1:site + 1 + len(suffix)]] != suffix):
            raise ValueError(f"{runner}: changed protobuf field reader request or continuation in {symbol}")

    edges = []
    for index, (address, encoding, operation) in enumerate(listing):
        if leaf <= address < leaf + length:
            continue
        branch = BRANCH.match(operation)
        if not branch or not leaf <= int(branch[2], 16) < leaf + length:
            continue
        if int(branch[2], 16) != leaf or branch[1] not in CALL_OPS or address not in expected:
            raise ValueError(f"{runner}: unexpected branch into {ENTRY} at {address:#x}")
        size = 5 if isa == "x86_64" else 4
        encoded = bytes.fromhex(encoding)
        encoded = encoded if isa == "x86_64" else encoded[::-1]
        if len(encoded) != size or call_target(isa, address, encoded) != leaf:
            raise ValueError(f"{runner}: encoded call at {address:#x} does not reach {ENTRY}")
        symbol, offset, setup, after = expected.pop(address)
        edges.append({"caller": symbol, "offset": offset,
                      "setup": setup, "result": after})
    if expected:
        raise ValueError(f"{runner}: missing the original calls to {ENTRY}")
    return edges


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "pb-next-test.o":
            raise ValueError(f"{runner}: expected one map definition of {symbol} in the vector object")
        return int(found[0][0], 16)
    symbols = subprocess.check_output([nm, "--defined-only", str(runner)], text=True)
    found = re.findall(r"^([0-9a-fA-F]+)\s+[tT]\s+" + re.escape(symbol) + r"$",
                       symbols, re.M)
    if len(found) != 1:
        raise ValueError(f"{runner}: expected one definition of {symbol}")
    return int(found[0], 16)


def check_vector_entry(runner, system, isa, model, nm, objdump):
    leaf = vector_address(runner, system, nm, ENTRY)
    entry = vector_address(runner, system, nm, "_test_pb_next" if system == "macos" else "test_pb_next")
    if text_bytes(runner, leaf, len(model), objdump) != model:
        raise ValueError(f"{runner}: vector executable has different {ENTRY} bytes")
    instructions = disassembly(runner, objdump, isa, f"--start-address={entry:#x}",
                               f"--stop-address={entry + 8:#x}")
    branch = BRANCH.match(instructions[0][2]) if instructions and instructions[0][0] == entry else None
    if not branch or branch[1] not in {"b", "j", "jmp", "jmpq"} or int(branch[2], 16) != leaf:
        raise ValueError(f"{runner}: direct test must tail-branch to {ENTRY}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--runner", type=Path)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--vectors-runner", type=Path, required=True)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    system, isa = args.target.split("-", 1)
    runner = args.runner or ROOT / "build" / args.target / ("runner.exe" if system == "windows" else "runner")
    images = json.loads(args.model.read_text())
    if set(images) != set(CALLS):
        raise ValueError("expected protobuf field reader images for each ISA")
    image = bytes(images[isa])
    leaf = linked_address(runner, args.target, len(image), args.nm, ENTRY)
    if text_bytes(runner, leaf, len(image), args.objdump) != image:
        raise ValueError(f"{runner}: linked bytes disagree with {ENTRY}'s reviewed image")
    check_vector_entry(args.vectors_runner, system, isa, image, args.nm, args.objdump)
    listing = disassembly(runner, args.objdump, isa)
    decoded = tuple(op for address, _, op in listing if leaf <= address < leaf + len(image))
    if len(decoded) != LENGTHS[isa]:
        raise ValueError(f"{runner}: unexpected decoded instructions {decoded}")
    print(json.dumps({
        "target": args.target, "entry": ENTRY, "address": leaf,
        "image_bytes": len(image), "decoded_instructions": len(decoded),
        "image_sha256": hashlib.sha256(image).hexdigest(),
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "vectors_sha256": hashlib.sha256(args.vectors_runner.read_bytes()).hexdigest(),
        "calls": caller_edge(runner, args.target, isa, leaf, len(image), args.nm, listing, args.objdump),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
