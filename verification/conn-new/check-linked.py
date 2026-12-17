#!/usr/bin/env python3
"""Check the linked connection allocation, its three callers and both allocator images."""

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
ENTRY = "libp2p_conn_new"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 55, "x86_64": 56, "riscv64": 62}
CALLEES = {
    "slot": ("libp2p_alloc_slot", {
        "arm64": (44, -95472), "x86_64": (59, -100816), "riscv64": (52, -73200),
    }),
    "heap": ("libp2p_heap_alloc", {
        "arm64": (96, -256), "x86_64": (118, -256), "riscv64": (108, -224),
    }),
}
# Each edge pins its caller frame, request stores, argument setup and offset handling.
CALLS = {
    "arm64": [
        ("libp2p_on_dial", "a9bb7bfd 910003fd a90107e0 f90013e2 f9400064 f9403825 d2800026 8b0528c5 a90293e5 9100a3e1 9100e3e2", 44,
         "a9bb7bfd 910003fd a90107e0 f90013e2 f9400064 f9403825 d2800026 8b0528c5 a90293e5 9100a3e1 9100e3e2", "a94107e0 f94013e2 f9401fe3 f9400844 91006085 f9400046 cb0500c6 8b050045 f9400827 b5000163"),
        ("libp2p_on_accepted", "a9bb7bfd 910003fd a90107e0 f90013e2 f9400064 a90293ff 9100a3e1 9100e3e2", 32,
         "a9bb7bfd 910003fd a90107e0 f90013e2 f9400064 a90293ff 9100a3e1 9100e3e2", "a94107e0 f94013e2 f9401fe3 f9400844 91006085 f9400046 cb0500c6 8b050045 f9400827 b5000143"),
        ("libp2p_q_connected", "a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 136,
         "d2808000 f9400b83 a9060fe0 aa1b03e0 910183e1 9101c3e2", "f9403be0 b4000040 8b000360 aa0003f4 b4000a34 91008280"),
    ],
    "x86_64": [
        ("libp2p_on_dial", "4883ec48 48893c24 4889742408 4889542410 488b01 4c8b4670 49c1e00a 4983c001 4c89442420 4889442428 488d742420 488d542430", 53,
         "4883ec48 48893c24 4889742408 4889542410 488b01 4c8b4670 49c1e00a 4983c001 4c89442420 4889442428 488d742420 488d542430", "488b3c24 488b742408 488b542410 488b4c2430 4c8b4210 4d8d4818 4c8b12 4d29ca 4901d1 4c8b5e10"),
        ("libp2p_on_accepted", "4883ec48 48893c24 4889742408 4889542410 488b01 48c744242000000000 4889442428 488d742420 488d542430", 45,
         "4883ec48 48893c24 4889742408 4889542410 488b01 48c744242000000000 4889442428 488d742420 488d542430", "488b3c24 488b742408 488b542410 488b4c2430 4c8b4210 4d8d4818 4c8b12 4d29ca 4901d1 4c8b5e10"),
        ("libp2p_q_connected", "53 55 4154 4155 4156 4157 4881ecc8000000 4889fb", 141,
         "bf00040000 48897c2420 498b4610 4889442428 4c89ff 488d742420 488d542430", "488b442430 4885c0 7403 4c01f8 4889c5 4885ed"),
    ],
    "riscv64": [
        ("libp2p_on_dial", "fb010113 00113023 00a13823 00b13c23 02c13023 0006b703 0705b783 00a79793 00178793 02f13423 02e13823 02810593 03810613", 52,
         "fb010113 00113023 00a13823 00b13c23 02c13023 0006b703 0705b783 00a79793 00178793 02f13423 02e13823 02810593 03810613", "01013503 01813583 02013603 03813683 01063703 01870793 00063803 40f80833 00f607b3 0105b883"),
        ("libp2p_on_accepted", "fb010113 00113023 00a13823 00b13c23 02c13023 0006b703 02013423 02e13823 02810593 03810613", 40,
         "fb010113 00113023 00a13823 00b13c23 02c13023 0006b703 02013423 02e13823 02810593 03810613", "01013503 01813583 02013603 03813683 01063703 01870793 00063803 40f80833 00f607b3 0105b883"),
        ("libp2p_q_connected", "716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 84aa", 100,
         "40000513 f8aa 010d3283 fc96 8566 188c 0110", "650a c111 9566 892a 0c090563 02090513"),
    ],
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
            raise ValueError(f"{runner}: changed connection request or continuation in {symbol}")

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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "conn-new-test.o":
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
    entry = vector_address(runner, system, nm, "_test_conn_new" if system == "macos" else "test_conn_new")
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
            raise ValueError(f"{runner}: connection allocation must call {name} at the bound address")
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
        raise ValueError("expected connection allocation and callee images for each ISA")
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
