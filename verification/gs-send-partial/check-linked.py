#!/usr/bin/env python3
"""Check the linked partial message, both callees and the event caller."""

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
ENTRY = "libp2p_gs_send_partial"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 61, "x86_64": 66, "riscv64": 62}

# Bind descriptor construction, the three pointers and the continuation.
PATHS = {
    "arm64": {
        "libp2p_on_partial_send": [
            [228, "a9bb7bfd 910003fd a90107e0 f90013e2 f9426003 b40006a3 f9408823 d3607c64 d360fc84 f9429c05 eb05009f 540005e2 f9429805 d2801706 9b061485 8b050007 f94000e8 d360fc63 d2c00026 8b060063 eb03011f 540004a1 f94024e8 927a0108 b4000448 f90017e4 f9001fe5 f9408c23 b40002a3 9100c3e2 97ffe9e6 f9401be3 92800004 eb04007f 540001e0 f9400be0 f94017e4 f942a405 9b050c83 f942a805 d2800806 9b061463 8b030003 f9400063 927d0063 b4000083 f9400fe1 91070021 14000005 f9400fe1 f9409023 b40000e3 9104a021 f9401fe3 f9001423 f9400be0 f94013e2", "d2800000"]
        ]
    },
    "x86_64": {
        "libp2p_on_partial_send": [
            [259, "4883ec48 48893c24 4889742408 4889542410 4883bfc004000000 0f84e8000000 488b8e10010000 4889ca 48c1e220 48c1ea20 483b9738050000 0f83c9000000 4869c2b8000000 48038730050000 4c8d0c07 48c1e920 49b80000000001000000 4c01c1 493b09 0f859d000000 4d8b4148 4983e040 0f848f000000 4889542418 4889442428 4883be1801000000 744e 488d542420 e829a2ffff 488b442420 4883f8ff 7439 488b3c24 488b4c2418 480faf8f48050000 4801c8 486bc040 48038750050000 4801f8 488b00 4883e008 740e 488b742408 4881c6c0010000 eb16 488b742408 4883be2001000000 741e 4881c628010000 488b442428 48894628 488b3c24 488b542410", "31c0"]
        ]
    },
    "riscv64": {
        "libp2p_on_partial_send": [
            [236, "fb010113 00113023 00a13823 00b13c23 02c13023 4c053683 0c068c63 1105b683 02069713 02075713 53853783 0cf77263 0b800793 02f707b3 53053803 010787b3 00f508b3 0008b283 0206d693 00100813 02081813 010686b3 08d29c63 0488b803 04087813 08080663 02e13423 02f13c23 1185b683 04068c63 03010613 dd5fb0ef 03013683 fff00713 04e68263 01013503 02813703 54853783 02f70733 00d706b3 04000813 030686b3 55053783 00f686b3 00d506b3 0006b683 0086f693 00068863 01813583 1c058593 0140006f 01813583 1205b683 00068e63 12858593 03813683 02d5b423 01013503 02013603", "00000513"]
        ]
    }
}

CALLEES = {
    "rpc": ("libp2p_gs_rpc", {"arm64": (80, -7472), "x86_64": (80, -8896), "riscv64": (80, -5424)}),
    "push": ("libp2p_gs_push", {"arm64": (228, 44448), "x86_64": (230, 48192), "riscv64": (228, 34800)}),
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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "gs-send-partial-test.o":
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
    entry = vector_address(runner, system, nm, "_test_gs_send_partial" if system == "macos" else "test_gs_send_partial")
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
        model = bytes(models[key + "-" + isa])
        callee = resolve(name, len(model))
        offset, distance = axes[isa]
        site = start + offset
        encoded = text_bytes(runner, site, 5 if isa == "x86_64" else 4, objdump)
        if callee != start - distance or call_target(isa, site, encoded) != callee:
            raise ValueError(f"{runner}: partial message must call {name} at the bound address")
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
    if set(images) != set(PATHS) | {key + "-" + axis for key in CALLEES for axis in PATHS}:
        raise ValueError("expected partial message and callee images for each ISA")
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
