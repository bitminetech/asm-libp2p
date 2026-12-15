#!/usr/bin/env python3
"""Bind topic lookup, its ten calls and the direct vector runner."""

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
ENTRY = "libp2p_topic_find"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 33, "x86_64": 29, "riscv64": 29}

# Each row pins the caller frame, call offset, argument setup and continuation.
CALLS = {
    "arm64": (
        ("libp2p_topic_get", "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10883ff", 112,
         "aa1b03e0 910403e1 91044022",
         "f9410be9 b100053f 540000c0 f942a36a 8b0a036a d280390b 9b0b2920 14000002 d2800000"),
        ("libp2p_rpc_sub", "a9a57bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 476,
         "aa1b03e0 910243e1 91044022",
         "f940d3e9 b100053f 540000c0 f942a36a 8b0a036a d280390b 9b0b2920 14000002 d2800000"),
        ("libp2p_rpc_msg", "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10a03ff", 232,
         "aa1b03e0 910583e1 91044022",
         "f9413be9 b100053f 540000c0 f942a36a 8b0a036a d280390b 9b0b2920 14000002 d2800000"),
        ("libp2p_rpc_partial", "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10a83ff", 340,
         "aa1b03e0 910603e1 91044022",
         "f9414be9 b100053f 540000c0 f942a36a 8b0a036a d280390b 9b0b2920 14000002 d2800000"),
        ("libp2p_ctl_graft", "a9a37bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 136,
         "aa1b03e0 9102c3e1 91044022",
         "f940e3e9 b100053f 540000c0 f942a36a 8b0a036a d280390b 9b0b2920 14000002 d2800000"),
        ("libp2p_ctl_prune", "a9a57bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 236,
         "aa1b03e0 910243e1 91044022",
         "f940d3e9 b100053f 540000c0 f942a36a 8b0a036a d280390b 9b0b2920 14000002 d2800000"),
        ("libp2p_ctl_ihave", "a9a47bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 232,
         "aa1b03e0 910283e1 91044022",
         "f940dbe9 b100053f 540000c0 f942a36a 8b0a036a d280390b 9b0b2920 14000002 d2800000"),
        ("libp2p_on_unsubscribe", "a9a57bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 108,
         "aa1b03e0 910243e1 91044022",
         "f940d3e9 b100053f 540000c0 f942a36a 8b0a036a d280390b 9b0b2920 14000002 d2800000"),
        ("libp2p_on_partial_send", "a9a67bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 224,
         "aa1b03e0 910203e1 91044022",
         "f940cbe9 b100053f 540000c0 f942a36a 8b0a036a d280390b 9b0b2920 14000002 d2800000"),
        ("libp2p_on_partial_score", "a9a77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 188,
         "aa1b03e0 9101c3e1 91044022",
         "f940c3e9 b100053f 540000c0 f942a36a 8b0a036a d280390b 9b0b2920 14000002 d2800000"),
    ),
    "x86_64": (
        ("libp2p_topic_get", "53 55 4154 4155 4156 4157 4881ece8010000", 104,
         "4c89ff 488db424c0000000 488d9610010000",
         "488b8424d0010000 4883f8ff 7413 4869c0c8010000 49038740050000 4c01f8 eb02 31c0"),
        ("libp2p_rpc_sub", "53 55 4154 4155 4156 4157 4881ec78010000", 520,
         "4c89ff 488d742450 488d9610010000",
         "488b842460010000 4883f8ff 7413 4869c0c8010000 49038740050000 4c01f8 eb02 31c0"),
        ("libp2p_rpc_msg", "53 55 4154 4155 4156 4157 4881ec48020000", 236,
         "4c89ff 488db42420010000 488d9610010000",
         "488b842430020000 4883f8ff 7413 4869c0c8010000 49038740050000 4c01f8 eb02 31c0"),
        ("libp2p_rpc_partial", "53 55 4154 4155 4156 4157 4881ec68020000", 431,
         "4c89ff 488db42440010000 488d9610010000",
         "488b842450020000 4883f8ff 7413 4869c0c8010000 49038740050000 4c01f8 eb02 31c0"),
        ("libp2p_ctl_graft", "53 55 4154 4155 4156 4157 4881ec98010000", 124,
         "4c89ff 488d742470 488d9610010000",
         "488b842480010000 4883f8ff 7413 4869c0c8010000 49038740050000 4c01f8 eb02 31c0"),
        ("libp2p_ctl_prune", "53 55 4154 4155 4156 4157 4881ec78010000", 205,
         "4c89ff 488d742450 488d9610010000",
         "488b842460010000 4883f8ff 7413 4869c0c8010000 49038740050000 4c01f8 eb02 31c0"),
        ("libp2p_ctl_ihave", "53 55 4154 4155 4156 4157 4881ec88010000", 268,
         "4c89ff 488d742460 488d9610010000",
         "488b842470010000 4883f8ff 7413 4869c0c8010000 49038740050000 4c01f8 eb02 31c0"),
        ("libp2p_on_unsubscribe", "53 55 4154 4155 4156 4157 4881ec78010000", 97,
         "4c89ff 488d742450 488d9610010000",
         "488b842460010000 4883f8ff 7413 4869c0c8010000 49038740050000 4c01f8 eb02 31c0"),
        ("libp2p_on_partial_send", "53 55 4154 4155 4156 4157 4881ec68010000", 231,
         "4c89ff 488d742440 488d9610010000",
         "488b842450010000 4883f8ff 7413 4869c0c8010000 49038740050000 4c01f8 eb02 31c0"),
        ("libp2p_on_partial_score", "53 55 4154 4155 4156 4157 4881ec58010000", 186,
         "4c89ff 488d742430 488d9610010000",
         "488b842440010000 4883f8ff 7413 4869c0c8010000 49038740050000 4c01f8 eb02 31c0"),
    ),
    "riscv64": (
        ("libp2p_topic_get", "dd010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 92,
         "8566 0a0c 11058613",
         "22013283 537d 00628c63 540cb303 9366 1c800393 027282b3 00530533 a011 4501"),
        ("libp2p_rpc_sub", "7121 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 350,
         "8566 110c 11058613",
         "72da 537d 00628c63 540cb303 9366 1c800393 027282b3 00530533 a011 4501"),
        ("libp2p_rpc_msg", "d7010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 168,
         "8566 1a8c 11058613",
         "28013283 537d 00628c63 540cb303 9366 1c800393 027282b3 00530533 a011 4501"),
        ("libp2p_rpc_partial", "d5010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 256,
         "8566 0b0c 11058613",
         "2a013283 537d 00628c63 540cb303 9366 1c800393 027282b3 00530533 a011 4501"),
        ("libp2p_ctl_graft", "7105 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 102,
         "8566 018c 11058613",
         "62de 537d 00628c63 540cb303 9366 1c800393 027282b3 00530533 a011 4501"),
        ("libp2p_ctl_prune", "7121 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 170,
         "8566 110c 11058613",
         "72da 537d 00628c63 540cb303 9366 1c800393 027282b3 00530533 a011 4501"),
        ("libp2p_ctl_ihave", "7145 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 182,
         "8566 190c 11058613",
         "629e 537d 00628c63 540cb303 9366 1c800393 027282b3 00530533 a011 4501"),
        ("libp2p_on_unsubscribe", "7121 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 90,
         "8566 110c 11058613",
         "72da 537d 00628c63 540cb303 9366 1c800393 027282b3 00530533 a011 4501"),
        ("libp2p_on_partial_send", "7161 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 168,
         "8566 090c 11058613",
         "729a 537d 00628c63 540cb303 9366 1c800393 027282b3 00530533 a011 4501"),
        ("libp2p_on_partial_score", "7125 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 136,
         "8566 010c 11058613",
         "62da 537d 00628c63 540cb303 9366 1c800393 027282b3 00530533 a011 4501"),
    ),
}


def caller_edge(runner, target, isa, leaf, length, nm, listing):
    indices = {address: index for index, (address, _, _) in enumerate(listing)}
    expected = {}
    for symbol, frame, offset, setup, after in CALLS[isa]:
        caller = linked_address(runner, target, 1, nm, symbol)
        prefix, args, suffix = frame.split(), setup.split(), after.split()
        start, site = indices[caller], indices[caller + offset]
        expected[caller + offset] = (symbol, offset, setup, after)
        if ([raw for _, raw, _ in listing[start:start + len(prefix)]] != prefix
                or [raw for _, raw, _ in listing[site - len(args):site]] != args
                or [raw for _, raw, _ in listing[site + 1:site + 1 + len(suffix)]] != suffix):
            raise ValueError(f"{runner}: changed topic key or continuation in {symbol}")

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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "topic-find-test.o":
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
    entry = vector_address(runner, system, nm, "_test_topic_find" if system == "macos" else "test_topic_find")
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
        raise ValueError("expected three independently pinned images")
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
        "calls": caller_edge(runner, args.target, isa, leaf, len(image), args.nm, listing),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
