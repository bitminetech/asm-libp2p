#!/usr/bin/env python3
"""Check the linked incremental multistream reader and its three caller sites."""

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
ENTRY = "libp2p_ms_take"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 59, "x86_64": 62, "riscv64": 56}

CALLS = {
    "arm64": [
        ("libp2p_conn_process", "a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 128,
         "91138260 910183e2 d2801409 92400b0a a9002849 f9000857 927df301",
         "a94787e0 8b000294 f100083f 54001060 b40006c1 aa1303e0 940000e1"),
        ("libp2p_conn_plain", "a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 84,
         "91138260 910183e2 d2801409 92400a8a a9002849 f9000855 927df281",
         'a94787e0 8b000294 cb0002b5 f100083f 540001c0 b40002c1 aa1303e0'),
        ("libp2p_stream_data", "a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 108,
         "91020260 910183e2 d2801109 92400a8a a9002849 f9000855 927df281",
         "a94787e0 8b000294 cb0002b5 f100083f 54000d40 b4000ea1 aa1303e0"),
    ],
    "x86_64": [
        ("libp2p_conn_process", "53 55 4154 4155 4156 4157 4881ecc8000000 4889fb", 142,
         "488dbbe0040000 488d542420 48c702a0000000 48894210 4889ce 4883e6f8 4889c8 4883e007 48894208",
         "488b442438 488b542440 4801c5 4883fa02 0f843a020000 4885d2 0f84e6000000"),
        ("libp2p_conn_plain", "53 55 4154 4155 4156 4157 4883ec58 4889fb", 81,
         "488dbbe0040000 488d542420 48c702a0000000 4c896210 4889ee 4883e6f8 4889e8 4883e007 48894208",
         "488b442438 488b542440 4801c5 4929c4 4883fa02 742a 4885d2"),
        ("libp2p_stream_data", "53 55 4154 4155 4156 4157 4881ecc8000000 4889fb", 110,
         "488dbb80000000 488d542420 48c70288000000 4c896210 4889ee 4883e6f8 4889e8 4883e007 48894208",
         "488b442438 488b542440 4801c5 4929c4 4883fa02 0f84be010000 4885d2"),
    ],
    "riscv64": [
        ("libp2p_conn_process", "716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de", 114,
         "4e048513 1890 0a000293 00563023 007b7293 00563423 01563823 ff8b7593",
         "652a 65ca 992a 4289 14558e63 c5cd 8526"),
        ("libp2p_conn_plain", "7135 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de", 78,
         "4e048513 1890 0a000293 00563023 00797293 00563423 01363823 ff897593",
         '652a 65ca 992a 40a989b3 4289 02558363 cd9d'),
        ("libp2p_stream_data", "716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de", 98,
         "08048513 1890 08800293 00563023 00797293 00563423 01363823 ff897593",
         "652a 65ca 992a 40a989b3 4289 10558163 10058f63"),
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
            raise ValueError(f"{runner}: changed multistream reader request or continuation in {symbol}")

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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "ms-take-test.o":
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
    entry = vector_address(runner, system, nm, "_test_ms_take" if system == "macos" else "test_ms_take")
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
        raise ValueError("expected multistream reader images for each ISA")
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
