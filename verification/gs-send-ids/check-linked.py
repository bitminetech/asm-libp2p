#!/usr/bin/env python3
"""Check the linked control message, both callees and all three callers."""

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
ENTRY = "libp2p_gs_send_ids"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 57, "x86_64": 62, "riscv64": 58}

# Check each caller's portable descriptor construction and continuation.
PATHS = {
    "arm64": {
        "libp2p_gs_idontwant": [
            [172, "a9bb7bfd 910003fd a90107e0 f9424805 b4000645 f9400026 eb0500df 540005e3 f9429c02 f9429803 f9400824 b4000562 f9400425 eb05007f 54000460 8b030006 f94000c5 d360fca5 f10004bf 540003c1 f94024c7 d2800148 8a0800e5 f10028bf 54000321 f94028c5 910004a5 b40002c5 8b040006 f94000c6 924004c5 f1000cbf 54000221 d342fce7 8a0700c5 f9401026 8a0600a5 b5000185 f90013e2 f90017e3 f9001be4 9100c021 f9001423", "f9400be0"]
        ],
        "libp2p_emit_gossip": [
            [
                816,
                "f94047e0 f9404be3 8b000360 aa1403e1 aa1503e2 aa1603e3 cb1b0000 aa0103e8 d2823801 f2a00001 f2c00001 f2e00001 8b010381 f9001420 d2800144 f9001824 f900203f 91012025 d2800144 f9400906 91008107 cb1b00e7 a90018a4 f90008a7 910060a5 910008c0 f10200df 9a803400 d2800244 a8c11847 cb1b00e7 a90018a4 f90008a7 910060a5 8b060000 91000800 f1000463 54ffff01 f9001c20 f90000bf aa1b03e0",
                "910006f7"
            ]
        ],
        "libp2p_ctl_ihave": [
            [
                788,
                "f9407be0 b4000080 8b000360 14000002 d2800000 a94613e3 b5fff6c0 8b1812e9 a9001123 91000718 17ffffb2 b4000738 f9404ac9 8b180129 f9004ac9 aa1603e0 aa1a03e1 aa1703e2 aa1803e3 cb1b0000 d2824d01 f2a00061 f2c00001 f2e00001 8b010381 f9001420 d2800244 f9001824 f900203f 91012025 d2800000 d2800144 a8c11847 cb1b00e7 a90018a4 f90008a7 910060a5 8b060000 91000800 f1000463 54ffff01 f9001c20 f90000bf aa1b03e0",
                "f90033f8"
            ]
        ]
    },
    "x86_64": {
        "libp2p_gs_idontwant": [
            [165, "4883ec48 48893c24 4889742408 488b8790040000 4885c0 0f84b9000000 483906 0f82b0000000 488b9738050000 488b8f30050000 4c8b4610 4885d2 0f8495000000 483b4e08 747b 4c8d0c0f 498b01 48c1e820 4883f801 756a 4d8b5148 4c89d0 4883e00a 4883f80a 7559 49837950ff 7452 4e8b1c07 4c89d8 4883e003 4883f803 7541 49c1ea02 4d21da 4c235620 7534 4889542410 48894c2418 4c89442420 4883c630 48894e28", "488b3c24"]
        ],
        "libp2p_emit_gossip": [
            [
                1054,
                "488b442448 488b7c2440 488b742450 488b542458 4c01f8 4889c7 4889ee 4c89e2 4c89e9 4c29ff 4989f3 498db6c0110000 48897e28 48c746300a000000 48c7464000000000 4c8d4648 49c7000a000000 4d8b4b10 498d4320 4c29f8 4d894808 49894010 4983c018 498d7903 4981f980000000 4883df00 41ba12000000 488b02 4c8b4a08 4883c210 4c29f8 4d8910 4d894808 49894010 4983c018 4a8d7c0f02 48ffc9 75d9 48897e38 49c70000000000 4c89ff",
                "48ff0424"
            ]
        ],
        "libp2p_ctl_ihave": [
            [
                965,
                "488b8424b0000000 4885c0 7407 4c01f8 eb02 31c0 4885c0 0f8579feffff 488b442408 48c1e004 48030424 488b4c2420 488908 488b4c2428 48894808 48ff442408 e951feffff 48837c240800 0f8400010000 488b442408 49018590000000 4c89ef 488b742418 488b1424 488b4c2408 4c29ff 498db668120300 48897e28 48c7463012000000 48c7464000000000 4c8d4648 31ff 41ba0a000000 488b02 4c8b4a08 4883c210 4c29f8 4d8910 4d894808 49894010 4983c018 4a8d7c0f02 48ffc9 75d9 48897e38 49c70000000000 4c89ff",
                "488d742408"
            ]
        ]
    },
    "riscv64": {
        "libp2p_gs_idontwant": [
            [164, "fb010113 00113023 00a13823 00b13c23 49053783 0a078e63 0005b803 0af86a63 53853603 53053683 0105b703 0a060263 0085b783 08f68463 00d50833 00083783 0207d793 00100293 06579a63 04883883 00a8f793 00a00293 06579263 05083783 00178793 04078c63 00e50833 00083803 00387793 00300293 04579263 0028d893 011877b3 0205b803 0107f7b3 02079863 02c13023 02d13423 02e13823 03058593 02d5b423", "01013503"]
        ],
        "libp2p_emit_gossip": [
            [
                638,
                "656a 768a 9566 85ca 864e 86d2 41950533 8e2e 6585 1c058593 95ea f588 4729 f998 0405b023 04858793 4729 010e3803 020e0893 419888b3 e398 0107b423 0117b823 07e1 08083293 00380513 40550533 4749 00063883 00863803 0641 419888b3 e398 0107b423 0117b823 07e1 9542 0509 16fd f2e5 fd88 0007b023 8566",
                "0a85"
            ]
        ],
        "libp2p_ctl_ihave": [
            [
                580,
                "6512 c501 9566 a011 4501 76c6 7766 fd15 004b1293 92d6 00d2b023 00e2b423 0b05 b72d 0a0b0b63 090a3283 92da 085a3823 8552 85e2 8656 86da 41950533 000315b7 26858593 95ea f588 4749 f998 0405b023 04858793 4501 4729 00063883 00863803 0641 419888b3 e398 0107b423 0117b823 07e1 9542 0509 16fd f2e5 fd88 0007b023 8566",
                "f8da"
            ]
        ]
    }
}

CALLEES = {
    "rpc": ("libp2p_gs_rpc", {"arm64": (60, -49520), "x86_64": (60, -54704), "riscv64": (60, -38384)}),
    "push": ("libp2p_gs_push", {"arm64": (212, 2400), "x86_64": (215, 2384), "riscv64": (212, 1840)}),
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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "gs-send-ids-test.o":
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
    entry = vector_address(runner, system, nm, "_test_gs_send_ids" if system == "macos" else "test_gs_send_ids")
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
            raise ValueError(f"{runner}: control message must call {name} at the bound address")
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
        raise ValueError("expected control message and callee images for each ISA")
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
