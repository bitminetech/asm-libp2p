#!/usr/bin/env python3
"""Check the linked stream allocation, its four callers and the slot allocator image."""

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
ENTRY = "libp2p_stream_new"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 68, "x86_64": 69, "riscv64": 77}
CALLEES = {
    "slot": ("libp2p_alloc_slot", {
        "arm64": (68, -30784), "x86_64": (83, -31840), "riscv64": (76, -26592),
    }),
}
# Pin each caller's frame, offset request, ID, local flag and result handling.
CALLS = {
    "arm64": (
        ("libp2p_stream_open", "a9b37bfd 910003fd f9000be0 f9000fe1 f90013e2 f9400023", 96,
         "a9b37bfd 910003fd f9000be0 f9000fe1 f90013e2 f9400023 f9001be3 8b000063 f9400464 d2800005 f276009f 54000101 f942e865 d2800026 f27f009f 54000040 d2800046 8b0500c6 f902e866 f9001fe5 d2800024 f90023e4 9100c3e1 910123e2", "f94027e3 b4000963 f9400be0 f9400fe4 f9001be3 8b000063"),
        ("libp2p_yamux_stream", "a9bb7bfd 910003fd a90107e0 f90013e2 f9400023 8b030003", 168,
         "91000484 f90027e4 f9400be0 f9400fe1 f9400024 f90017e4 9100a3e1",
         "f94013e2 f9400043 b4000123 f9400be0 8b030003 d2800084 f9000c64"),
        ('libp2p_mplex_frame', 'a9b07bfd 910003fd f9000be0 f9000fe2 f90013e3 f9001fe1 f9400024 f9001be4 f9400825', 204, 'f9401fe1 f9400425 924008a5 f9402fe4 f10000bf 54000321 f100009f 540011c1 f9400be0 f9401be4 f90023e4 910103e1 910163e2', 'f9402fe4 f100009f 54001141 f9400be0 f9401be4 8b000084 f9401fe1 f9400425 910014a5 f90023e5 91198084 f90027e4 f94027e0 910103e1'),
        ('libp2p_q_opened', 'a9b87bfd 910003fd aa0003e3 aa0103e0 aa0303e1 f9000be0 f9000fe1 f90013e2 f9400824 f90017e4 f9401023 b4000423', 248, 'f94027e4 b4000244 f9400be0 8b000084 f9400085 d360fca5 f10018bf 54000181 f94017e4 b40002a4 f9002be4 d2800003 f9002fe3 910123e1 9100c3e2', 'f9401be4 b4000044 14000009'),
    ),
    "x86_64": (
        ("libp2p_stream_open", "4881ece8000000 48897c2420 4889742428 4889542430 488b0e 48894c2440", 120,
         "4881ece8000000 48897c2420 4889742428 4889542430 488b0e 48894c2440 4801f9 4c8b4108 49c7c100000000 49f7c000040000 7528 4c8b89d0050000 49c7c201000000 49f7c002000000 7407 49c7c202000000 4d01ca 4c8991d0050000 4c894c2448 49c7c001000000 4c89442450 488d742440 488d542458", "488b4c2458 4885c9 0f848d010000 488b7c2420 4c8b442428 48894c2440"),
        ("libp2p_yamux_stream", "4883ec48 48893c24 4889742408 4889542410 488b0e 4801f9", 201,
         "4883c001 4889442438 488b3c24 488b742408 488b06 4889442418 488d742418",
         "488b542410 488b02 4885c0 7422 488b3c24 4801f8 48c7401804000000"),
        ('libp2p_mplex_frame', '4881ec08010000 48897c2410 4889542418 48894c2420 4889742438 4c8b06 4c89442430 4c8b4e10 49c7c201000000 49c1e214', 245, '488b742438 4c8b4e08 4983e107 4c8b442458 4983f900 7576 4983f800 0f85d2020000 488b7c2410 4c8b442430 4c89442440 488d742440 488d542458', '4c8b442458 4983f800 0f85be020000 488b7c2410 4c8b442430 4901f8 488b742438 4c8b4e08 4983c105 4c894c2440 4981c060060000 4c89442448 488b7c2448 488d742440'),
        ('libp2p_q_opened', '4881ec98000000 4889f9 4889f7 4889ce 48897c2420 4889742428 4889542430 4c8b4610 4c89442438 488b4e20 4885c9 0f84ae000000', 309, '4c8b442458 4d85c0 744b 488b7c2420 4901f8 4d8b08 49c1e920 4983f906 7536 4c8b442438 4d85c0 7460 4c89442460 48c7c100000000 48894c2468 488d742458 488d542440', '4c8b442440 4d85c0 7402 eb25'),
    ),
    "riscv64": (
        ("libp2p_stream_open", "f3010113 00113423 00a13823 00b13c23 02c13023 0005b683", 96,
         "f3010113 00113423 00a13823 00b13c23 02c13023 0005b683 02d13823 00a686b3 0086b703 00000793 40077813 02081063 5d06b783 00100813 00277893 00088463 00200813 00f80833 5d06b823 02f13c23 00100713 04e13023 03010593 04810613", "04813683 12068663 01013503 01813703 02d13823 00a686b3"),
        ("libp2p_yamux_stream", "fb010113 00113023 00a13823 00b13c23 02c13023 0005b683", 172,
         "00170713 04e13423 01013503 01813583 0005b703 02e13423 02810593",
         "02013603 00063683 02068263 01013503 00d506b3 00400713 00e6bc23"),
        ('libp2p_mplex_frame', 'f0010113 00113423 00a13823 00c13c23 02d13023 02b13c23 0005b703 02e13823 0105b783', 188, '03813583 0085b783 0077f793 05813703 04079e63 22071463 01013503 03013703 04e13023 04010593 05810613', '05813703 20071e63 01013503 03013703 00a70733 03813583 0085b783 00578793 04f13023 66070713 04e13423 04813503 04010593'),
        ('libp2p_q_opened', 'f8010113 00113423 00050693 00058513 00068593 00a13823 00b13c23 02c13023 0105b703 02e13423 0205b683 08068063', 244, '04813703 04070463 01013503 00a70733 00073783 0207d793 00600813 03079863 02813703 04070a63 04e13823 00000693 04d13c23 04810593 03010613', '03013703 00070463 0240006f'),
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
            raise ValueError(f"{runner}: changed stream request or continuation in {symbol}")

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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "stream-new-test.o":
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
    entry = vector_address(runner, system, nm, "_test_stream_new" if system == "macos" else "test_stream_new")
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
        if callee != start + distance or call_target(isa, site, encoded) != callee:
            raise ValueError(f"{runner}: stream allocation must call {name} at the bound address")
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
    if set(images) != set(CALLS) | {key + "-" + axis for key in CALLEES for axis in CALLS}:
        raise ValueError("expected stream allocation and callee images for each ISA")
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
        "calls": caller_edge(runner, args.target, isa, leaf, len(image), args.nm, listing),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
