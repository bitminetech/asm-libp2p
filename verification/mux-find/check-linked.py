#!/usr/bin/env python3
"""Bind the reviewed leaf and all five muxer call sites to the linked images."""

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
ENTRY = "libp2p_mux_find"
BRANCH = re.compile(r'^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)')
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 23, "x86_64": 21, "riscv64": 21}

# Both callers reserve 32 aligned local bytes for the query and offset.
# Check the saved connection, ID and flags, side selection, argument setup,
# result reconstruction and first consumer for each direct edge.
CALLS = {
    "x86_64": {
        "libp2p_yamux_stream": (
            "4883ec48 48893c24 4889742408 4889542410 488b0e 4801f9",
            (
                (64, "4883ec48 48893c24 4889742408 4889542410 488b0e 4801f9 48894c2430 488b81f0050000 4889442418 488b4608 4889442420 488b4610 4889442428 488d742418",
                 "488b542410 488b02 488b4c2428 4885c9 7425 4885c0"),
                (114, "48c744242800000000 488b3c24 488d742418",
                 "e9a0000000"),
            ),
        ),
        "libp2p_mplex_frame": ('4881ec08010000 48897c2410 4889542418 48894c2420 4889742438 4c8b06 4c89442430 4c8b4e10 49c7c201000000 49c1e214', ((181, '4881ec08010000 48897c2410 4889542418 48894c2420 4889742438 4c8b06 4c89442430 4c8b4e10 49c7c201000000 49c1e214 4983c201 4d39d1 0f836f030000 4c8b5608 49c1ea1f 4983fa00 0f855d030000 4c8b5608 4983e207 4983fa07 0f844b030000 4901f8 4d8988c0050000 49c7c3ffffffff 4d8998b8050000 49c7c300000000 4d8998c8050000 4d8b88f0050000 4c894c2440 4c8b4e08 49c1e903 4c894c2448 4983e201 4c89542450 488d742440 488d542458', '488b742438 4c8b4e08 4983e107 4c8b442458 4983f900 7576 4983f800 0f85d2020000 488b7c2410 4c8b442430 4c89442440 488d742440 488d542458'),)),
    },
    "arm64": {
        "libp2p_yamux_stream": (
            "a9bb7bfd 910003fd a90107e0 f90013e2 f9400023 8b030003",
            (
                (56, "a9bb7bfd 910003fd a90107e0 f90013e2 f9400023 8b030003 f90023e3 f942f864 f90017e4 f9400424 f9001be4 f9400824 f9001fe4 9100a3e1",
                 "f94013e2 f9400043 f9401fe4 b40000e4 b5000543 f9001fff"),
                (92, "f9001fff f9400be0 9100a3e1",
                 "14000025"),
            ),
        ),
        "libp2p_mplex_frame": ('a9b07bfd 910003fd f9000be0 f9000fe2 f90013e3 f9001fe1 f9400024 f9001be4 f9400825', ((148, 'a9b07bfd 910003fd f9000be0 f9000fe2 f90013e3 f9001fe1 f9400024 f9001be4 f9400825 d2800026 d36cacc6 910004c6 eb0600bf 540015c2 f9400426 d35ffcc6 f10000df 54001541 f9400426 924008c6 f1001cdf 540014c0 8b000084 f902e085 92800007 f902dc87 d2800007 f902e487 f942f885 f90023e5 f9400425 d343fca5 f90027e5 924000c6 f9002be6 910103e1 910163e2', 'f9401fe1 f9400425 924008a5 f9402fe4 f10000bf 54000321 f100009f 540011c1 f9400be0 f9401be4 f90023e4 910103e1 910163e2'),)),
    },
    "riscv64": {
        "libp2p_yamux_stream": (
            "fb010113 00113023 00a13823 00b13c23 02c13023 0005b683",
            (
                (60, "fb010113 00113023 00a13823 00b13c23 02c13023 0005b683 00d506b3 04d13023 5f06b703 02e13423 0085b703 02e13823 0105b703 02e13c23 02810593",
                 "02013603 00063683 03813703 00070e63 0a069463 02013c23"),
                (96, "02013c23 01013503 02810593",
                 "0940006f"),
            ),
        ),
        "libp2p_mplex_frame": ('f0010113 00113423 00a13823 00c13c23 02d13023 02b13c23 0005b703 02e13823 0105b783', ((140, 'f0010113 00113423 00a13823 00c13c23 02d13023 02b13c23 0005b703 02e13823 0105b783 00100813 01481813 00180813 2907fe63 0085b803 01f85813 28081863 0085b803 00787813 00700293 28580063 00a70733 5cf73023 fff00893 5b173c23 00000893 5d173423 5f073783 04f13023 0085b783 0037d793 04f13423 00187813 05013823 04010593 05810613', '03813583 0085b783 0077f793 05813703 04079e63 22071463 01013503 03013703 04e13023 04010593 05810613'),)),
    },
}


def caller_edge(runner, target, isa, leaf, length, nm, listing):
    indices = {address: index for index, (address, _, _) in enumerate(listing)}
    expected = {}
    for name, (frame, sites) in CALLS[isa].items():
        caller = linked_address(runner, target, 1, nm, name)
        start = indices[caller]
        if [raw for _, raw, _ in listing[start:start + len(frame.split())]] != frame.split():
            raise ValueError(f"{runner}: changed frame or saved arguments in {name}")
        for offset, setup, continuation in sites:
            at = indices[caller + offset]
            before = listing[at-len(setup.split()):at]
            after = listing[at+1:at+1+len(continuation.split())]
            if ([raw for _, raw, _ in before] != setup.split() or
                    [raw for _, raw, _ in after] != continuation.split()):
                raise ValueError(f"{runner}: changed arguments or consumer at {name}+{offset}")
            expected[caller + offset] = (name, offset, setup, continuation)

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
        name, offset, setup, continuation = expected.pop(address)
        edges.append({"caller": name, "offset": offset, "setup": setup, "continuation": continuation})
    if expected:
        raise ValueError(f"{runner}: missing the original calls to {ENTRY}")
    return edges


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "mux-find-test.o":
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
    entry = vector_address(runner, system, nm, "_test_mux_find" if system == "macos" else "test_mux_find")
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
