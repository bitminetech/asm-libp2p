#!/usr/bin/env python3
"""Bind the event removal, Copy call and pump edge to their linked images."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess

ROOT = Path(__file__).resolve().parents[2]
COMMON = runpy.run_path(str(ROOT / "tests/verify/wake_at_linked_image.py"))
COPY = runpy.run_path(str(ROOT / "verification/copy/check-linked.py"))
ENTRY = "libp2p_qev_drop"
CALLER = "libp2p_quic_pump"
CALLEE = "libp2p_copy"
VECTOR = "test_qev_drop"

LENGTH = {"arm64": 124, "x86_64": 110, "riscv64": 78}
COPY_CALL = {"arm64": 112, "x86_64": 100, "riscv64": 68}
PUMP = {
    "arm64": (260, 40, "a9b97bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb",
              "f903e77f aa1403e0 d2825301 f2a00121 f2c00001 f2e00001 8b010381"),
    "x86_64": (170, 29, "53 55 4154 4155 4156 4157 4883ec38",
               "49c787c807000000000000 4889ef 498db698120900"),
    "riscv64": (164, 36, "7119 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee",
                "7c0cb423 854a 000915b7 29858593 95ea"),
}
CALL = re.compile(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?: |$)")
JUMP = re.compile(r"^(?:b|j|jmpq?) (0x[0-9a-f]+)(?: |$)")
TRANSFER = re.compile(r"^(?:callq?|bl|b|j[a-z.]*|cbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?: |$)")


def target_of(op, pattern):
    match = pattern.match(op)
    return int(match[1], 16) if match else None


def object_address(path, system, nm, symbol, object_name="qev-drop-test.o"):
    if system == "macos":
        linkmap = path.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        rows = re.findall(r"^0x([0-9a-fA-F]+)\s+0x([0-9a-fA-F]+)\s+\[\s*(\d+)\]\s+"
                          + re.escape(symbol) + r"$", linkmap, re.M)
        addresses = [address for address, extent, owner in rows
                     if len(rows) == 1 and int(extent, 16) > 0 and Path(objects.get(owner, "")).name == object_name]
    else:
        symbols = subprocess.check_output([nm, "--defined-only", str(path)], text=True)
        addresses = re.findall(r"^([0-9a-fA-F]+)\s+[tT]\s+" + re.escape(symbol) + r"$",
                               symbols, re.M)
    if len(addresses) != 1:
        raise ValueError(f"{path}: expected one definition of {symbol}")
    return int(addresses[0], 16)


def check_copy_call(image_path, objdump, isa, entry, copy, wrapper_bytes, copy_bytes):
    for address, expected in ((entry, wrapper_bytes), (copy, copy_bytes)):
        if COMMON["text_bytes"](image_path, address, len(expected), objdump) != expected:
            raise ValueError(f"{image_path}: reviewed bytes differ at {address:#x}")
    listing = COMMON["disassembly"](image_path, objdump, isa, f"--start-address={entry:#x}",
                                    f"--stop-address={entry + len(wrapper_bytes):#x}")
    edges = [(address - entry, target_of(op, CALL)) for address, _, op in listing
             if target_of(op, CALL) is not None]
    if edges != [(COPY_CALL[isa], copy)]:
        raise ValueError(f"{image_path}: expected one call from the wrapper to Copy, got {edges}")


def check_pump(runner, objdump, isa, entry, pump, quic_step):
    listing = COMMON["disassembly"](runner, objdump, isa)
    positions = {address: index for index, (address, _, _) in enumerate(listing)}
    offset, next_round, prologue, setup = PUMP[isa]
    begin = positions[pump]
    if [row[1] for row in listing[begin:begin + len(prologue.split())]] != prologue.split():
        raise ValueError(f"{runner}: the pump frame differs")
    call = positions[pump + offset]
    before = setup.split()
    ready = listing[call - len(before):call]
    if [row[1] for row in ready] != before:
        raise ValueError(f"{runner}: the pump argument setup differs")
    if target_of(listing[call - len(before) - 1][2], CALL) != quic_step:
        raise ValueError(f"{runner}: argument setup must directly follow the linked quic_step call")
    if (target_of(listing[call][2], CALL) != entry or
            target_of(listing[call + 1][2], JUMP) != pump + next_round):
        raise ValueError(f"{runner}: the pump's call or next-round continuation differs")
    incoming = [address for address, _, op in listing
                if not entry <= address < entry + LENGTH[isa]
                and (destination := target_of(op, TRANSFER)) is not None
                and entry <= destination < entry + LENGTH[isa]]
    if incoming != [pump + offset]:
        raise ValueError(f"{runner}: unexpected incoming edges to the wrapper: {incoming}")
    return {"caller": CALLER, "offset": offset, "setup": before, "continuation": next_round}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("target", choices=COMMON["TARGETS"])
    parser.add_argument("--runner", required=True, type=Path)
    parser.add_argument("--vectors-runner", dest="vectors", required=True, type=Path)
    parser.add_argument("--model", required=True, type=Path)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    system, isa = args.target.split("-", 1)
    images = json.loads(args.model.read_text())
    if set(images) != set(LENGTH) or any(set(row) != {ENTRY, CALLEE} for row in images.values()):
        raise ValueError("expected the wrapper and Copy on each ISA")
    wrapper = {key: row[ENTRY] for key, row in images.items()}
    copy = {key: row[CALLEE] for key, row in images.items()}
    if set(wrapper) != set(LENGTH) or any(len(wrapper[k]) != size for k, size in LENGTH.items()):
        raise ValueError("expected all three complete wrapper byte images")
    wrapper_bytes = bytes(wrapper[isa])
    copy_bytes = bytes(copy[isa])

    def linked(symbol, size):
        return COMMON["linked_address"](args.runner, args.target, size, args.nm, symbol)

    entry = linked(ENTRY, len(wrapper_bytes))
    leaf = COPY["macos_arm64_address"](args.runner, len(copy_bytes)) if args.target == "macos-arm64" else linked(CALLEE, len(copy_bytes))
    check_copy_call(args.runner, args.objdump, isa, entry, leaf, wrapper_bytes, copy_bytes)
    vector_entry = object_address(args.vectors, system, args.nm, ENTRY)
    vector_copy = object_address(args.vectors, system, args.nm, CALLEE)
    check_copy_call(args.vectors, args.objdump, isa, vector_entry, vector_copy, wrapper_bytes, copy_bytes)
    adapter = object_address(args.vectors, system, args.nm, "_" + VECTOR if system == "macos" else VECTOR)
    adapter_ops = COMMON["disassembly"](args.vectors, args.objdump, isa,
                                       f"--start-address={adapter:#x}", f"--stop-address={adapter + 8:#x}")
    if not any(address == adapter and target_of(op, JUMP) == vector_entry for address, _, op in adapter_ops):
        raise ValueError(f"{args.vectors}: the vector entry must jump to the wrapper")
    pump = linked(CALLER, 1)
    quic_step = object_address(args.runner, system, args.nm,
                               "_quic_step" if system == "macos" else "quic_step", "quic.o")
    caller = check_pump(args.runner, args.objdump, isa, entry, pump, quic_step)
    print(json.dumps({
        "target": args.target, "entry": ENTRY, "address": entry, "caller": caller,
        "callee": CALLEE, "callee_address": leaf, "callee_call_offset": COPY_CALL[isa],
        "image_sha256": hashlib.sha256(wrapper_bytes).hexdigest(),
        "copy_sha256": hashlib.sha256(copy_bytes).hexdigest(),
        "runner_sha256": hashlib.sha256(args.runner.read_bytes()).hexdigest(),
        "vectors_sha256": hashlib.sha256(args.vectors.read_bytes()).hexdigest(),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
