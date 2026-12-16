#!/usr/bin/env python3
"""Check the linked delivery caps, counter call and first-delivery requests."""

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
ENTRY = "libp2p_score_delivery"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 38, "x86_64": 55, "riscv64": 80}
CALLEES = {
    "counter": ("libp2p_behaviour_penalty", {"riscv64": (164, -368)}),
}

PATHS = {
    "arm64": {
        "libp2p_on_partial_score": [
            [136, "a9bb7bfd 910003fd a90107e0 f9408823 d3607c64 d360fc84 f9429c05 eb05009f 540003a2 f9429805 d2801706 9b061485 8b050005 f94000a5 d360fc63 d2c00026 8b060063 eb0300bf 54000261 f90017e4 9100c3e2 97ffd7cf f9401be3 92800004 eb04007f 54000180 f9400be0 f9400fe3 f9408c63 d2800024 f9001fe4 9100a3e1 f100047f 54000061", "14000002"]
        ],
        "libp2p_score_valid": [
            [
                72,
                "a9bc7bfd 910003fd f9000be0 f9400023 f9400424 91005822 f9001be3 d2800025 f9001fe5 b40001c4 79400045 91000842 d1000484 f9000fe2 f90013e4 f90017e5 f9400be0 9100a3e1",
                "f9400fe2"
            ]
        ],
        "libp2p_score_duplicate": [
            [
                124,
                "a9bb7bfd 910003fd a90107e0 f9400c23 8b030003 f9401864 f9400025 f9402066 f100009f 540003e0 d3607cc6 d360fcc6 f100089f 54000280 f100049f 540004a1 f942a007 d2803908 9b081cc7 8b070007 f940d0e7 f9401028 f9401c69 cb090108 eb0800ff 54000363 f90017e5 f9001be6 d2800004 f9001fe4 9100a3e1",
                "14000014"
            ]
        ]
    },
    "x86_64": {
        "libp2p_on_partial_score": [
            [141, "4883ec48 48893c24 4889742408 488b8e10010000 4889ca 48c1e220 48c1ea20 483b9738050000 7371 4869c2b8000000 48038730050000 4801f8 48c1e920 49b80000000001000000 4c01c1 483b08 754a 4889542418 488d542420 e89254ffff 488b442420 4883f8ff 7430 488b3c24 488b4c2408 488b8918010000 48c744242801000000 488d742418 4883f901 7507", "eb05"]
        ],
        "libp2p_score_valid": [
            [
                73,
                "4883ec38 48893c24 488b0e 488b5608 488d7616 48894c2420 48c744242801000000 4885d2 743d 0fb706 4883c602 4883ea01 4889742408 4889542410 4889442418 488b3c24 488d742418",
                "488b742408"
            ]
        ],
        "libp2p_score_duplicate": [
            [
                122,
                "4883ec48 48893c24 4889742408 488b4e18 4801f9 488b5130 4c8b06 4c8b4940 4883fa00 747b 49c1e120 49c1e920 4883fa02 744e 4883fa01 0f8593000000 4969c1c8010000 48038740050000 4801f8 488b80a0010000 488b5620 482b5138 4839d0 726e 4c89442418 4c894c2420 48c744242800000000 488d742418",
                "eb4f"
            ]
        ]
    },
    "riscv64": {
        "libp2p_on_partial_score": [
            [132, "fb010113 00113023 00a13823 00b13c23 1105b683 02069713 02075713 53853783 06f77863 0b800793 02f707b3 53053803 010787b3 00f507b3 0007b783 0206d693 00100813 02081813 010686b3 04d79263 02e13423 03010613 a98f80ef 03013683 fff00713 02e68663 01013503 01813683 1186b683 00100713 02e13c23 02810593 00e69663", "0080006f"]
        ],
        "libp2p_score_valid": [
            [
                72,
                "fc010113 00113023 00a13423 0005b683 0085b703 01658613 02d13823 00100793 02f13c23 02070c63 00065783 00260613 fff70713 00c13c23 02e13023 02f13423 00813503 02810593",
                "01813603"
            ]
        ],
        "libp2p_score_duplicate": [
            [
                124,
                "fb010113 00113023 00a13823 00b13c23 0185b683 00d506b3 0306b703 0005b783 0406b803 06070e63 02081813 02085813 00200893 05170863 00100893 09171e63 1c800893 031808b3 54053703 00e888b3 011508b3 1a08b883 0205b703 0386b683 40d70733 06e8ea63 02f13423 03013823 00000713 02e13c23 02810593",
                "0580006f"
            ]
        ]
    }
}


def caller_edge(runner, target, isa, leaf, length, nm, listing, objdump):
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    expected = {}
    for caller, paths in PATHS[isa].items():
        origin = linked_address(runner, target, 1, nm, caller)
        for offset, setup, after in paths:
            pc = origin + offset
            at = positions[pc]
            if [row[1] for row in listing[at-len(setup.split()):at]] != setup.split() or listing[at+1][1] != after:
                raise ValueError(f"{runner}: changed argument or continuation at {caller}+{offset}")
            expected[pc] = dict(caller=caller, offset=offset)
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
        edges.append(expected.pop(address))
    if expected:
        raise ValueError(f"{runner}: missing the original calls to {ENTRY}")
    return edges


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "score-delivery-test.o":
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
    entry = vector_address(runner, system, nm, "_test_score_delivery" if system == "macos" else "test_score_delivery")
    if text_bytes(runner, leaf, len(model), objdump) != model:
        raise ValueError(f"{runner}: vector executable has different {ENTRY} bytes")
    instructions = disassembly(runner, objdump, isa, f"--start-address={entry:#x}",
                               f"--stop-address={entry + 8:#x}")
    branch = BRANCH.match(instructions[0][2]) if instructions and instructions[0][0] == entry else None
    if not branch or branch[1] not in {"b", "j", "jmp", "jmpq"} or int(branch[2], 16) != leaf:
        raise ValueError(f"{runner}: direct test must tail-branch to {ENTRY}")


def check_callees(runner, isa, start, resolve, objdump, models):
    results = {}
    for key, (name, axes) in CALLEES.items():
        if isa not in axes:
            continue
        model = bytes(models[key + "-" + isa])
        callee = resolve(name, len(model))
        offset, distance = axes[isa]
        site = start + offset
        encoded = text_bytes(runner, site, 5 if isa == "x86_64" else 4, objdump)
        if callee != start + distance or call_target(isa, site, encoded) != callee:
            raise ValueError(f"{runner}: delivery body must call {name} at the bound address")
        if text_bytes(runner, callee, len(model), objdump) != model:
            raise ValueError(f"{runner}: {name} image mismatch")
        results[name] = dict(address=callee, call=site, image_sha256=hashlib.sha256(model).hexdigest())
    return results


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
    if set(images) != set(PATHS) | {"counter-riscv64"}:
        raise ValueError("expected delivery body and callee images for each ISA")
    image = bytes(images[isa])
    leaf = linked_address(runner, args.target, len(image), args.nm, ENTRY)
    if text_bytes(runner, leaf, len(image), args.objdump) != image:
        raise ValueError(f"{runner}: linked bytes disagree with {ENTRY}'s reviewed image")
    check_vector_entry(args.vectors_runner, system, isa, image, args.nm, args.objdump)
    callee = check_callees(runner, isa, leaf,
        lambda name, size: linked_address(runner, args.target, size, args.nm, name), args.objdump, images)
    vector = args.vectors_runner
    vector_callee = check_callees(vector, isa, vector_address(vector, system, args.nm, ENTRY),
        lambda name, size: vector_address(vector, system, args.nm, name), args.objdump, images)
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
        "callee": callee, "vector_callee": vector_callee,
        "calls": caller_edge(runner, args.target, isa, leaf, len(image), args.nm, listing, args.objdump),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
