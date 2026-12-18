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
        ("libp2p_rpc_sub", "a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10983ff", 664,
         "aa1b03e0 910243e1 91044022",
         "f940d3e9 b100053f 540000c0 f942a36a 8b0a036a d280390b 9b0b2920 14000002 d2800000"),
        ("libp2p_rpc_msg", "a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10a03ff", 288,
         "aa1b03e0 910583e1 91044022",
         "f9413be9 b100053f 540000c0 f942a36a 8b0a036a d280390b 9b0b2920 14000002 d2800000"),
        ("libp2p_rpc_partial", "a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10a83ff", 396,
         "aa1b03e0 910603e1 91044022",
         "f9414be9 b100053f 540000c0 f942a36a 8b0a036a d280390b 9b0b2920 14000002 d2800000"),
        ("libp2p_ctl_graft", "a9a37bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 148,
         "aa1b03e0 9102c3e1 91044022",
         "f940e3e9 b100053f 540000c0 f942a36a 8b0a036a d280390b 9b0b2920 14000002 d2800000"),
        ("libp2p_ctl_prune", "a9a27bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 292,
         "aa1b03e0 910243e1 91044022",
         "f940d3e9 b100053f 540000c0 f942a36a 8b0a036a d280390b 9b0b2920 14000002 d2800000"),
        ("libp2p_ctl_ihave", "a9a17bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 256,
         "aa1b03e0 910283e1 91044022",
         "f940dbe9 b100053f 540000c0 f942a36a 8b0a036a d280390b 9b0b2920 14000002 d2800000"),
        ("libp2p_on_unsubscribe", "a9a57bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 108,
         "aa1b03e0 910243e1 91044022",
         "f940d3e9 b100053f 540000c0 f942a36a 8b0a036a d280390b 9b0b2920 14000002 d2800000"),
        ("libp2p_on_partial_send", "a9bb7bfd 910003fd a90107e0", 120,
         "a9bb7bfd 910003fd a90107e0 f90013e2 f9426003 b40006a3 f9408823 d3607c64 d360fc84 f9429c05 eb05009f 540005e2 f9429805 d2801706 9b061485 8b050007 f94000e8 d360fc63 d2c00026 8b060063 eb03011f 540004a1 f94024e8 927a0108 b4000448 f90017e4 f9001fe5 f9408c23 b40002a3 9100c3e2",
         "f9401be3 92800004 eb04007f 540001e0 f9400be0 f94017e4 f942a405 9b050c83 f942a805 d2800806 9b061463 8b030003 f9400063 927d0063 b4000083 f9400fe1 91070021 14000005 f9400fe1 f9409023 b40000e3 9104a021 f9401fe3 f9001423 f9400be0 f94013e2 94001a53 d2800000 a8c57bfd d65f03c0"),
        ("libp2p_on_partial_score", "a9bb7bfd 910003fd a90107e0", 84,
         "a9bb7bfd 910003fd a90107e0 f9408823 d3607c64 d360fc84 f9429c05 eb05009f 540003a2 f9429805 d2801706 9b061485 8b050005 f94000a5 d360fc63 d2c00026 8b060063 eb0300bf 54000261 f90017e4 9100c3e2",
         "f9401be3 92800004 eb04007f 54000180 f9400be0 f9400fe3 f9408c63 d2800024 f9001fe4 9100a3e1 f100047f 54000061 97fff38e 14000002 940001c4 d2800000 a8c57bfd d65f03c0"),
    ),
    "x86_64": (
        ("libp2p_rpc_sub", "53 55 4154 4155 4156 4157 4881ec78020000", 781,
         "4c89ff 488d742450 488d9610010000",
         "488b842460010000 4883f8ff 7413 4869c0c8010000 49038740050000 4c01f8 eb02 31c0"),
        ("libp2p_rpc_msg", "53 55 4154 4155 4156 4157 4881ec78020000", 356,
         "4c89ff 488db42420010000 488d9610010000",
         "488b842430020000 4883f8ff 7413 4869c0c8010000 49038740050000 4c01f8 eb02 31c0"),
        ("libp2p_rpc_partial", "53 55 4154 4155 4156 4157 4881ec98020000", 558,
         "4c89ff 488db42440010000 488d9610010000",
         "488b842450020000 4883f8ff 7413 4869c0c8010000 49038740050000 4c01f8 eb02 31c0"),
        ("libp2p_ctl_graft", "53 55 4154 4155 4156 4157 4881ec98010000", 162,
         "4c89ff 488d742470 488d9610010000",
         "488b842480010000 4883f8ff 7413 4869c0c8010000 49038740050000 4c01f8 eb02 31c0"),
        ("libp2p_ctl_prune", "53 55 4154 4155 4156 4157 4881eca8010000", 330,
         "4c89ff 488d742450 488d9610010000",
         "488b842460010000 4883f8ff 7413 4869c0c8010000 49038740050000 4c01f8 eb02 31c0"),
        ("libp2p_ctl_ihave", "53 55 4154 4155 4156 4157 4881ecb8010000", 310,
         "4c89ff 488d742460 488d9610010000",
         "488b842470010000 4883f8ff 7413 4869c0c8010000 49038740050000 4c01f8 eb02 31c0"),
        ("libp2p_on_unsubscribe", "53 55 4154 4155 4156 4157 4881ec78010000", 97,
         "4c89ff 488d742450 488d9610010000",
         "488b842460010000 4883f8ff 7413 4869c0c8010000 49038740050000 4c01f8 eb02 31c0"),
        ("libp2p_on_partial_send", "4883ec48 48893c24 4889742408", 146,
         "4883ec48 48893c24 4889742408 4889542410 4883bfc004000000 0f84e8000000 488b8e10010000 4889ca 48c1e220 48c1ea20 483b9738050000 0f83c9000000 4869c2b8000000 48038730050000 4c8d0c07 48c1e920 49b80000000001000000 4c01c1 493b09 0f859d000000 4d8b4148 4983e040 0f848f000000 4889542418 4889442428 4883be1801000000 744e 488d542420",
         "488b442420 4883f8ff 7439 488b3c24 488b4c2418 480faf8f48050000 4801c8 486bc040 48038750050000 4801f8 488b00 4883e008 740e 488b742408 4881c6c0010000 eb16 488b742408 4883be2001000000 741e 4881c628010000 488b442428 48894628 488b3c24 488b542410 e848720000 31c0 4883c448 c3"),
        ("libp2p_on_partial_score", "4883ec48 48893c24 4889742408", 89,
         "4883ec48 48893c24 4889742408 488b8e10010000 4889ca 48c1e220 48c1ea20 483b9738050000 7371 4869c2b8000000 48038730050000 4801f8 48c1e920 49b80000000001000000 4c01c1 483b08 754a 4889542418 488d542420",
         "488b442420 4883f8ff 7430 488b3c24 488b4c2408 488b8918010000 48c744242801000000 488d742418 4883f901 7507 e80ecbffff eb05 e847070000 31c0 4883c448 c3"),
    ),
    "riscv64": (
        ("libp2p_rpc_sub", "d4010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 524,
         "8566 110c 11058613",
         "72da 537d 00628c63 540cb303 9366 1c800393 027282b3 00530533 a011 4501"),
        ("libp2p_rpc_msg", "d4010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 230,
         "8566 1a8c 11058613",
         "28013283 537d 00628c63 540cb303 9366 1c800393 027282b3 00530533 a011 4501"),
        ("libp2p_rpc_partial", "d2010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 318,
         "8566 0b0c 11058613",
         "2a013283 537d 00628c63 540cb303 9366 1c800393 027282b3 00530533 a011 4501"),
        ("libp2p_ctl_graft", "7105 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 122,
         "8566 018c 11058613",
         "62de 537d 00628c63 540cb303 9366 1c800393 027282b3 00530533 a011 4501"),
        ("libp2p_ctl_prune", "7141 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 216,
         "8566 110c 11058613",
         "72da 537d 00628c63 540cb303 9366 1c800393 027282b3 00530533 a011 4501"),
        ("libp2p_ctl_ihave", "7101 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 204,
         "8566 190c 11058613",
         "629e 537d 00628c63 540cb303 9366 1c800393 027282b3 00530533 a011 4501"),
        ("libp2p_on_unsubscribe", "7121 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 90,
         "8566 110c 11058613",
         "72da 537d 00628c63 540cb303 9366 1c800393 027282b3 00530533 a011 4501"),
        ("libp2p_on_partial_send", "fb010113 00113023 00a13823", 124,
         "fb010113 00113023 00a13823 00b13c23 02c13023 4c053683 0c068c63 1105b683 02069713 02075713 53853783 0cf77263 0b800793 02f707b3 53053803 010787b3 00f508b3 0008b283 0206d693 00100813 02081813 010686b3 08d29c63 0488b803 04087813 08080663 02e13423 02f13c23 1185b683 04068c63 03010613",
         "03013683 fff00713 04e68263 01013503 02813703 54853783 02f70733 00d706b3 04000813 030686b3 55053783 00f686b3 00d506b3 0006b683 0086f693 00068863 01813583 1c058593 0140006f 01813583 1205b683 00068e63 12858593 03813683 02d5b423 01013503 02013603 544050ef 00000513 00013083 05010113 00008067"),
        ("libp2p_on_partial_score", "fb010113 00113023 00a13823", 88,
         "fb010113 00113023 00a13823 00b13c23 1105b683 02069713 02075713 53853783 06f77863 0b800793 02f707b3 53053803 010787b3 00f507b3 0007b783 0206d693 00100813 02081813 010686b3 04d79263 02e13423 03010613",
         "03013683 fff00713 02e68663 01013503 01813683 1186b683 00100713 02e13c23 02810593 00e69663 f6cfd0ef 0080006f 514000ef 00000513 00013083 05010113 00008067"),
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
