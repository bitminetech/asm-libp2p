#!/usr/bin/env python3
"""Check the linked protobuf field reader and its ten caller sites."""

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
        ("libp2p_rpc_control", "a9b67bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 72,
         "aa1403e0 aa1503e1 eb000022 9a9f2042 92400803 927df000 910183e1 a9000823",
         "910183e6 a94004c0 a9410cc2 a94214c4 8b1400a5 f100085f 8b140066 9a8300c3"),
        ("libp2p_rpc_handle", "a9b57bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 172,
         "aa1403e0 aa1503e1 eb000022 9a9f2042 92400803 927df000 910203e1 a9000823",
         "910203e6 a94004c0 a9410cc2 a94214c4 8b1400a5 f100085f 8b140066 9a8300c3"),
        ('libp2p_rpc_sub', 'a9bf7bfd 910003fd d109c3ff f9000be0 f9000fe1 f90013e2', 144, 'f90023e5 d2800006 f90027e6 f9002be6 f9003fe6 f90043e6 f9400be0 f9401fe4 8b040000 927df000 92400884 f9004be4 f94023e5 f9004fe5 910243e1', 'f9404be4 f100009f 54000580 f100049f 540018a1 f9401fe4 f94023e5 f9405fe6 cb0600a5 f90023e5'),
        ('libp2p_rpc_msg', 'a9bf7bfd 910003fd d109c3ff f9000be0 f9000fe1 f90013e2', 148, 'd2800006 f90027e6 f9002be6 f9002fe6 f9003fe6 f90043e6 f9400be0 f9401fe4 8b040000 927df000 92400884 f9004be4 f94023e5 f9004fe5 910243e1', 'f9404be4 f100009f 54000480 f100049f 540019e1 f9401fe4 f94023e5 f9405fe6 cb0600a5 f90023e5'),
        ('libp2p_rpc_partial', 'a9a17bfd 910003fd f9000be0 f9000fe1 f90013e2 f90017e3', 188, 'f90033e6 f90037e6 f9003be6 f9003fe6 f90043e6 f90047e6 f9400be0 f9401fe4 8b040000 927df000 92400884 f9004be4 f94023e5 f9004fe5 910243e1', 'f9404be4 f100009f 540004a0 f100049f 54001281 f9401fe4 f94023e5 f9405fe6 cb0600a5 f90023e5'),
        ("libp2p_ctl_prune", "a9b87bfd 910003fd f9000be1 f9000fe2 f90013e3 f9400024 8b040004", 88,
         "f94017e4 f9401be5 927df080 92400886 f9002be6 f9002fe5 910143e1",
         "f9402be4 f100049f 54000401 f94017e4 f9401be5 f9403fe6 8b060087 f90017e7"),
        ("libp2p_ctl_ihave", "a9a17bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 424,
         "aa1403e0 aa1503e1 eb000022 9a9f2042 92400803 927df000 910703e1 a9000823",
         "910703e6 a94004c0 a9410cc2 a94214c4 8b1400a5 f100085f 8b140066 9a8300c3"),
        ("libp2p_ctl_iwant", "a9b17bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 152,
         "aa1403e0 aa1503e1 eb000022 9a9f2042 92400803 927df000 910303e1 a9000823",
         "910303e6 a94004c0 a9410cc2 a94214c4 8b1400a5 f100085f 8b140066 9a8300c3"),
    ],
    "x86_64": [
        ("libp2p_noise_payload", "53 55 4154 4155 4156 4157 4883ec68", 85,
         "4889ef 4c89e6 31c0 4829fe 480f42f0 4889fa 4883e207 4883e7f8 4889542430 4889742438 488d742430",
         "488b442430 488b542438 488b4c2440 488b742448 488b7c2450 4c8b442458 4901e8 4883f902 4c8d0c2e 490f44f1"),
        ("libp2p_noise_payload", "53 55 4154 4155 4156 4157 4883ec68", 306,
         "4889ef 4c89e6 31c0 4829fe 480f42f0 4889fa 4883e207 4883e7f8 4889542430 4889742438 488d742430",
         "488b442430 488b542438 488b4c2440 488b742448 488b7c2450 4c8b442458 4901e8 4883f902 4c8d0c2e 490f44f1"),
        ("libp2p_rpc_control", "53 55 4154 4155 4156 4157 4883ec68", 65,
         "4889ef 4c89e6 31c0 4829fe 480f42f0 4889fa 4883e207 4883e7f8 4889542420 4889742428 488d742420",
         "488b442420 488b542428 488b4c2430 488b742438 488b7c2440 4c8b442448 4901e8 4883f902 4c8d0c2e 490f44f1"),
        ("libp2p_rpc_handle", "53 55 4154 4155 4156 4157 4883ec78", 191,
         "4889ef 4c89e6 31c0 4829fe 480f42f0 4889fa 4883e207 4883e7f8 4889542440 4889742448 488d742440",
         "488b442440 488b542448 488b4c2450 488b742458 488b7c2460 4c8b442468 4901e8 4883f902 4c8d0c2e 490f44f1"),
        ('libp2p_rpc_sub', '4881ec88020000 48897c2410 4889742418 4889542420 48894c2428', 170, '4c894c2440 49c7c200000000 4c89542448 4c89542450 4c89542478 4c89942480000000 488b7c2410 4c8b442438 4c01c7 4883e7f8 4983e007 4c89842490000000 4c8b4c2440 4c898c2498000000 488db42490000000', '4c8b842490000000 4983f800 0f84d6000000 4983f801 0f85af030000 4c8b442438 4c8b4c2440 4c8b9424b8000000 4d29d1 4c894c2440'),
        ('libp2p_rpc_msg', '4881ec88020000 48897c2410 4889742418 4889542420 48894c2428', 175, '49c7c200000000 4c89542448 4c89542450 4c89542458 4c89542478 4c89942480000000 488b7c2410 4c8b442438 4c01c7 4883e7f8 4983e007 4c89842490000000 4c8b4c2440 4c898c2498000000 488db42490000000', '4c8b842490000000 4983f800 0f84b6000000 4983f801 0f85eb030000 4c8b442438 4c8b4c2440 4c8b9424b8000000 4d29d1 4c894c2440'),
        ('libp2p_rpc_partial', '4881ecf8010000 48897c2410 4889742418 4889542420 48894c2428', 233, '4c89542460 4c89542468 4c89542470 4c89542478 4c89942480000000 4c89942488000000 488b7c2410 4c8b442438 4c01c7 4883e7f8 4983e007 4c89842490000000 4c8b4c2440 4c898c2498000000 488db42490000000', '4c8b842490000000 4983f800 0f84b4000000 4983f801 0f85d8020000 4c8b442438 4c8b4c2440 4c8b9424b8000000 4d29d1 4c894c2440'),
        ("libp2p_ctl_prune", "4881ec88000000 4889742410 4889542418 48894c2420 48033e 48897c2428 4c8b4608", 102,
         "488b7c2428 4c8b442430 4989f9 4883e7f8 4983e107 4c894c2450 4c89442458 488d742450",
         "488b442450 4883f801 0f858a000000 488b7c2428 4c8b442430 4c8b4c2478 4e8d140f 4c89542428 4d29c8 4c89442430"),
        ("libp2p_ctl_ihave", "53 55 4154 4155 4156 4157 4881ecb8010000", 497,
         "4889ef 4c89e6 31c0 4829fe 480f42f0 4889fa 4883e207 4883e7f8 4889942480010000 4889b42488010000 488db42480010000",
         "488b842480010000 488b942488010000 488b8c2490010000 488bb42498010000 488bbc24a0010000 4c8b8424a8010000 4901e8 4883f902 4c8d0c2e 490f44f1"),
        ("libp2p_ctl_iwant", "53 55 4154 4155 4156 4157 4881ecb8000000", 184,
         "4889ef 4c89e6 31c0 4829fe 480f42f0 4889fa 4883e207 4883e7f8 4889942480000000 4889b42488000000 488db42480000000",
         "488b842480000000 488b942488000000 488b8c2490000000 488bb42498000000 488bbc24a0000000 4c8b8424a8000000 4901e8 4883f902 4c8d0c2e 490f44f1"),
    ],
    "riscv64": [
        ("libp2p_noise_payload", "7171 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 70,
         "854a 85ce 00a5b2b3 12fd 8d89 0055f5b3 00757613 9961 e132 e52e 010c",
         "650a 65aa 664a 66ea 770a 77aa 97ca 4289 00561363 96ca"),
        ("libp2p_noise_payload", "7171 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 184,
         "854a 85ce 00a5b2b3 12fd 8d89 0055f5b3 00757613 9961 e132 e52e 010c",
         "650a 65aa 664a 66ea 770a 77aa 97ca 4289 00561363 96ca"),
        ("libp2p_rpc_control", "7171 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 64,
         "854a 85ce 00a5b2b3 12fd 8d89 0055f5b3 00757613 9961 f8b2 fcae 188c",
         "7546 75e6 660a 66aa 674a 67ea 97ca 4289 00561363 96ca"),
        ("libp2p_rpc_handle", "7131 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 130,
         "854a 85ce 00a5b2b3 12fd 8d89 0055f5b3 00757613 9961 e932 ed2e 090c",
         "654a 65ea 760a 76aa 774a 77ea 97ca 4289 00561363 96ca"),
        ('libp2p_rpc_sub', 'd8010113 00113423 00a13823 00b13c23 02c13023 02d13423', 140, '04f13023 00000813 05013423 05013823 07013c23 09013023 01013503 03813703 00e50533 ff857513 00777713 08e13823 04013783 08f13c23 09010593', '09013703 0a070263 00100293 30571063 03813703 04013783 0b813803 410787b3 04f13023 00e80833'),
        ('libp2p_rpc_msg', 'd8010113 00113423 00a13823 00b13c23 02c13023 02d13423', 144, '00000813 05013423 05013823 05013c23 07013c23 09013023 01013503 03813703 00e50533 ff857513 00777713 08e13823 04013783 08f13c23 09010593', '09013703 08070863 00100293 34571063 03813703 04013783 0b813803 410787b3 04f13023 00e80833'),
        ('libp2p_rpc_partial', 'e1010113 00113423 00a13823 00b13c23 02c13023 02d13423', 180, '07013023 07013423 07013823 07013c23 09013023 09013423 01013503 03813703 00e50533 ff857513 00777713 08e13823 04013783 08f13c23 09010593', '09013703 08070a63 00100293 22571663 03813703 04013783 0b813803 410787b3 04f13023 00e80833'),
        ("libp2p_ctl_prune", "f8010113 00113423 00b13823 00c13c23 02d13023 0005b703 00e50733", 88,
         "02813703 03013783 ff877513 00777813 05013823 04f13c23 05010593",
         "05013703 00100793 06f71e63 02813703 03013783 07813803 010708b3 03113423 410787b3 02f13823"),
        ("libp2p_ctl_ihave", "7101 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 318,
         "854a 85ce 00a5b2b3 12fd 8d89 0055f5b3 00757613 9961 ebb2 efae 0b8c",
         "655e 65fe 761e 76be 775e 77fe 97ca 4289 00561363 96ca"),
        ("libp2p_ctl_iwant", "7111 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 116,
         "854a 85ce 00a5b2b3 12fd 8d89 0055f5b3 00757613 9961 e9b2 edae 098c",
         "654e 65ee 760e 76ae 774e 77ee 97ca 4289 00561363 96ca"),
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
