#!/usr/bin/env python3
"""Bind StreamAppend's actual bytes and Identify call boundary to the reviewed images."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess

ROOT = Path(__file__).resolve().parents[2]
COMMON = runpy.run_path(str(ROOT / "tests/verify/wake_at_linked_image.py"))
TARGETS = COMMON["TARGETS"]
linked_address = COMMON["linked_address"]
text_bytes = COMMON["text_bytes"]
disassembly = COMMON["disassembly"]
ENTRY = "libp2p_stream_append"
CALLER = "libp2p_identify"
PINS = {
    "x86_64": (53, 0x74e, 216, 32, "4881ecd8000000",
               "4889d8 4c29f8 488b4c2408 4889442420 48894c2428 4c89ff 488d742420", "48834b1808"),
    "arm64": (72, 0x4d8, 304, 0, "a9b27bfd", "cb1b0269 a90063e9 aa1b03e0 910003e1",
              "f9400e69 b27d0129 f9000e69"),
    "riscv64": (44, 0x37a, 320, 112, "7129", "419482b3 f896 fcda 8566 188c",
                "0184b283 0082e293 0054bc23"),
}
CALL = re.compile(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?: |$)")
TRANSFER = re.compile(r"^(?:callq?|bl|b|j[a-z.]*|cbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?: |$)")
JUMP = re.compile(r"^(?:b|j|jmpq?) (0x[0-9a-f]+)(?: |$)")


def vector_address(path, platform, nm, name):
    if platform == "macos":
        path_map = path.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", path_map, re.M))
        records = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                             + re.escape(name) + r"$", path_map, re.M)
        addresses = [addr for addr, owner in records
                     if Path(objects.get(owner, "")).name == "stream-append-test.o"]
    else:
        symbols = subprocess.check_output([nm, "--defined-only", str(path)], text=True)
        addresses = re.findall(r"^([0-9a-fA-F]+)\s+[tT]\s+" + re.escape(name) + r"$",
                               symbols, re.M)
    if len(addresses) != 1:
        raise ValueError(f"{path}: expected one vector definition of {name}")
    return int(addresses[0], 16)


def check_caller(runner, target, isa, entry, nm, listing):
    length, offset, extent, slot, prologue, setup, continuation = PINS[isa]
    start = linked_address(runner, target, 1, nm, CALLER)
    index = {a: i for i, (a, _, _) in enumerate(listing)}
    alloc = index[start] + (6 if isa == "x86_64" else 0)
    if listing[alloc][1] != prologue or slot % 8 or slot + 16 > extent:
        raise ValueError(f"{runner}: Identify's call frame differs")
    call_site = start + offset
    call = index[call_site]
    opcode = CALL.match(listing[call][2])
    before, after = setup.split(), continuation.split()
    if (not opcode or int(opcode[1], 16) != entry
            or [r[1] for r in listing[call - len(before):call]] != before
            or [r[1] for r in listing[call + 1:call + 1 + len(after)]] != after):
        raise ValueError(f"{runner}: Identify's argument or continuation bytes differ")
    incoming = [a for a, _, op in listing if not entry <= a < entry + length
                and (edge := TRANSFER.match(op)) and entry <= int(edge[1], 16) < entry + length]
    if incoming != [call_site]:
        raise ValueError(f"{runner}: unexpected transfer into StreamAppend {incoming}")
    return {"caller": CALLER, "offset": offset, "frame": extent, "input_slot": slot,
            "setup": before, "continuation": after}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--vectors-runner", type=Path, required=True)
    parser.add_argument("--runner", type=Path)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--objdump", default="llvm-objdump")
    args = parser.parse_args()
    system, isa = args.target.split("-", 1)
    runner = args.runner or ROOT / "build" / args.target / ("runner.exe" if system == "windows" else "runner")
    vector = args.vectors_runner
    model = json.loads(args.model.read_text())
    if set(model) != set(PINS) or any(len(code) != PINS[arch][0] for arch, code in model.items()):
        raise ValueError("expected complete images from all three reviewed models")
    image = bytes(model[isa])
    entry = linked_address(runner, args.target, len(image), args.nm, ENTRY)
    vector_leaf = vector_address(vector, system, args.nm, ENTRY)
    for path, address in ((runner, entry), (vector, vector_leaf)):
        if text_bytes(path, address, len(image), args.objdump) != image:
            raise ValueError(f"{path}: linked StreamAppend bytes differ")
    listing = disassembly(runner, args.objdump, isa)
    caller = check_caller(runner, args.target, isa, entry, args.nm, listing)
    prior = runpy.run_path(str(ROOT / "tests/verify/stream_conn_linked_image.py"))
    connection = linked_address(runner, args.target, 1, args.nm, prior["LEAF"])
    prior_edges = prior["check_callers"](runner, args.target, isa, connection, args.nm, listing)
    adapter = "_test_stream_append" if system == "macos" else "test_stream_append"
    adapter_pc = vector_address(vector, system, args.nm, adapter)
    rows = disassembly(vector, args.objdump, isa,
                       f"--start-address={adapter_pc:#x}", f"--stop-address={adapter_pc + 8:#x}")
    matched = next((JUMP.match(op) for a, _, op in rows if a == adapter_pc), None)
    if not matched or int(matched[1], 16) != vector_leaf:
        raise ValueError(f"{vector}: vector adapter does not enter StreamAppend")
    print(json.dumps({
        "target": args.target, "entry": ENTRY, "address": entry, "caller": caller,
        "prior_callers": {"stream_conn": prior_edges},
        "image_sha256": hashlib.sha256(image).hexdigest(),
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "vectors_sha256": hashlib.sha256(vector.read_bytes()).hexdigest(),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
