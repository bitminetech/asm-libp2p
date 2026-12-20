#!/usr/bin/env python3
"""Check the linked yamux stream selection, its caller and all four callee images."""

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
ENTRY = "libp2p_yamux_stream"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 64, "x86_64": 65, "riscv64": 66}
CALLEES = {
    "mux_find": ("libp2p_mux_find", {
        "arm64": ([56, 92], -1008),
        "x86_64": ([64, 114], -976),
        "riscv64": ([60, 96], -848),
    }),
    "mux_rst": ("libp2p_mux_rst", {
        "arm64": ([228], -912),
        "x86_64": ([270], -896),
        "riscv64": ([232], -768),
    }),
    "stream_new": ("libp2p_stream_new", {
        "arm64": ([168], -8048),
        "x86_64": ([201], -8208),
        "riscv64": ([172], -1888),
    }),
    "alloc_slot": ("libp2p_alloc_slot", {
        "arm64": ([68], -30784),
        "x86_64": ([83], -31840),
        "riscv64": ([76], -26592),
    }),
}

# Frame allocation, connection offset, stream ID, search side and result conversion.
CALLS = {
    "arm64": (
        ('libp2p_yamux_frame', 'a9b07bfd 910003fd f9000be0 f9000fe2 f90013e3 f9001fe1 f9400024 f9001be4 8b000084', 324, 'a9b07bfd 910003fd f9000be0 f9000fe2 f90013e3 f9001fe1 f9400024 f9001be4 8b000084 f942cc87 aa0703e5 92401ca5 f10000bf 54001e41 aa0703e5 d348fca5 92401ca5 f90037e5 aa0703e5 d350fca5 92401ca5 d378dca5 aa0703e6 d358fcc6 92401cc6 aa0600a5 f9003be5 aa0703e5 d360fca5 92401ca5 d378dca5 aa0703e6 d368fcc6 92401cc6 aa0600a5 d378dca5 aa0703e6 d370fcc6 92401cc6 aa0600a5 d378dca5 aa0703e6 d378fcc6 aa0600a5 f90027e5 f942d087 aa0703e5 92401ca5 d378dca5 aa0703e6 d348fcc6 92401cc6 aa0600a5 d378dca5 aa0703e6 d350fcc6 92401cc6 aa0600a5 d378dca5 aa0703e6 d358fcc6 92401cc6 aa0600a5 f90017e5 f94037e6 f10008df 54001280 f10008df 54001762 f94027e5 f10000bf 54001700 f9401be6 f90023e6 f9403be5 924000a5 d2800026 cb0500c6 f9002be6 910103e1 910163e2', 'f9402fe5 b10004bf 54001560 f9400be0 f9401be4 8b000084 f9403be6 f902e486 f10000bf 54000e60 910163e1 910183e2'),
    ),
    "x86_64": (
        ('libp2p_yamux_frame', '4881ec08010000 48897c2410 4889542418 48894c2420 4889742438 4c8b06 4c89442430 4901f8 4d8b9898050000 4d89d9', 368, '4881ec08010000 48897c2410 4889542418 48894c2420 4889742438 4c8b06 4c89442430 4901f8 4d8b9898050000 4d89d9 4981e1ff000000 4983f900 0f858c040000 4d89d9 49c1e908 4981e1ff000000 4c894c2468 4d89d9 49c1e910 4981e1ff000000 49c1e108 4d89da 49c1ea18 4981e2ff000000 4d09d1 4c894c2470 4d89d9 49c1e920 4981e1ff000000 49c1e108 4d89da 49c1ea28 4981e2ff000000 4d09d1 49c1e108 4d89da 49c1ea30 4981e2ff000000 4d09d1 49c1e108 4d89da 49c1ea38 4d09d1 4c894c2448 4d8b98a0050000 4d89d9 4981e1ff000000 49c1e108 4d89da 49c1ea08 4981e2ff000000 4d09d1 49c1e108 4d89da 49c1ea10 4981e2ff000000 4d09d1 49c1e108 4d89da 49c1ea18 4981e2ff000000 4d09d1 4c894c2428 4c8b542468 4983fa02 0f84ed020000 4983fa02 0f8398030000 4c8b4c2448 4983f900 0f8489030000 4c8b542430 4c89542440 4c8b4c2470 4983e101 49c7c201000000 4d29ca 4c89542450 488d742440 488d542458', '4c8b4c2458 4983f9ff 0f8449030000 488b7c2410 4c8b442430 4901f8 4c8b542470 4d8990c8050000 4983f900 0f8443020000 488d742458 488d542460'),
    ),
    "riscv64": (
        ('libp2p_yamux_frame', 'f0010113 00113423 00a13823 00c13c23 02d13023 02b13c23 0005b703 02e13823 00a70733', 316, 'f0010113 00113423 00a13823 00c13c23 02d13023 02b13c23 0005b703 02e13823 00a70733 59873883 00088793 0ff7f793 3a079263 00088793 0087d793 0ff7f793 06f13423 00088793 0107d793 0ff7f793 00879793 00088813 01885813 0ff87813 0107e7b3 06f13823 00088793 0207d793 0ff7f793 00879793 00088813 02885813 0ff87813 0107e7b3 00879793 00088813 03085813 0ff87813 0107e7b3 00879793 00088813 03885813 0107e7b3 04f13423 5a073883 00088793 0ff7f793 00879793 00088813 00885813 0ff87813 0107e7b3 00879793 00088813 01085813 0ff87813 0107e7b3 00879793 00088813 01885813 0ff87813 0107e7b3 02f13423 06813803 00200293 22580a63 00200293 2c587463 04813783 2c078063 03013803 05013023 07013783 0017f793 00100813 40f80833 05013823 04010593 05810613', '05813783 fff00293 28578663 01013503 03013703 00a70733 07013803 5d073423 1a078e63 05810593 06010613'),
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
            raise ValueError(f"{runner}: changed Yamux request or continuation in {symbol}")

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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "yamux-stream-test.o":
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
    entry = vector_address(runner, system, nm, "_test_yamux_stream" if system == "macos" else "test_yamux_stream")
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
        offsets, distance = axes[isa]
        origin = resolve("libp2p_stream_new", 1) if key == "alloc_slot" else start
        if callee != origin + distance:
            raise ValueError(f"{runner}: {name} moved from its bound address")
        sites = [origin + offset for offset in offsets]
        for site in sites:
            encoded = text_bytes(runner, site, 5 if isa == "x86_64" else 4, objdump)
            if call_target(isa, site, encoded) != callee:
                raise ValueError(f"{runner}: instruction at {site:#x} does not call {name}")
        if text_bytes(runner, callee, len(model), objdump) != model:
            raise ValueError(f"{runner}: {name} image mismatch")
        results[name] = dict(address=callee, calls=sites, image_sha256=hashlib.sha256(model).hexdigest())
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
        raise ValueError("expected yamux stream selection and callee images for each ISA")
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
