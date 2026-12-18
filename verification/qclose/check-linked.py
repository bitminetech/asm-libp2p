#!/usr/bin/env python3
"""Bind QClose and its QEvent invocation to the production and direct-vector images."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess

ROOT = Path(__file__).resolve().parents[2]
SHARED = runpy.run_path(str(ROOT / "tests/verify/wake_at_linked_image.py"))
TARGETS = SHARED["TARGETS"]
disassembly = SHARED["disassembly"]
linked_address = SHARED["linked_address"]
text_bytes = SHARED["text_bytes"]
CLOSE = "libp2p_qclose"
EVENT = "libp2p_qevent"
CALL = re.compile(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?:\s|$)")
EDGE = re.compile(r"^(?:callq?|bl|b|j[a-z.]*|cbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
NESTED = {"x86_64": (42, 47, -80), "arm64": (36, 40, -96), "riscv64": (26, 30, -64)}
CALLERS = {
    "x86_64": {
        "libp2p_q_connected": (654, 32, "4881ecf8000000",
            "488b7b10 48897c2420 498bbfe0050000 4c01ff 488d742420",
            "4881c4f8000000 415f 415e 415d"),
        "libp2p_quic_gather": (957, 32, "4881ece8000000",
            "48897c2420 498bbfe0050000 4c01ff 488d742420",
            "4885c0 0f85f8010000 48816308fffdffff"),
    },
    "arm64": {
        "libp2p_q_connected": (588, 96, "a9ad7bfd",
            "f9400a60 f90033e0 f942f360 8b000360 910183e1",
            "a94573fb a9446bf9 a94363f7 a9425bf5"),
        "libp2p_quic_gather": (784, 96, "a9ae7bfd",
            "f90033e0 f942f360 8b000360 910183e1",
            "b5000ce0 f9400669 9276f929 f9000669"),
    },
    "riscv64": {
        "libp2p_q_connected": (418, 112, "7129",
            "6888 f8aa 5e0cb503 9566 188c",
            "6082 6422 64c2 6962"),
        "libp2p_quic_gather": (516, 112, "7169",
            "f8aa 5e0cb503 9566 188c",
            "18051263 0084b283 dff2f293 0054b423"),
    },
}


def check_callers(runner, target, isa, close, size, listing, nm):
    indices = {addr: idx for idx, (addr, _, _) in enumerate(listing)}
    expected = {}
    checked = []
    for name, (offset, slot, frame, prefix, suffix) in CALLERS[isa].items():
        start = linked_address(runner, target, 1, nm, name)
        prologue = indices[start] + (6 if isa == "x86_64" else 0)
        if listing[prologue][1] != frame:
            raise ValueError(f"{runner}: wrong frame for {name}")
        call = indices[start + offset]
        before, after = prefix.split(), suffix.split()
        if ([row[1] for row in listing[call-len(before):call]] != before or
                [row[1] for row in listing[call+1:call+1+len(after)]] != after):
            raise ValueError(f"{runner}: {name}+{offset:#x} differs at buffer setup or return")
        actual = CALL.match(listing[call][2])
        if not actual or int(actual[1], 16) != close:
            raise ValueError(f"{runner}: {name}+{offset:#x} does not call {CLOSE}")
        expected[start + offset] = name
        checked.append({"caller": name, "offset": offset, "input_slot": slot})
    for addr, _, instruction in listing:
        transfer = EDGE.match(instruction)
        if close <= addr < close + size or not transfer:
            continue
        if close <= int(transfer[1], 16) < close + size and expected.pop(addr, None) is None:
            raise ValueError(f"{runner}: unexpected edge into {CLOSE} at {addr:#x}")
    if expected:
        raise ValueError(f"{runner}: missing {CLOSE} callers {expected}")
    return checked


def vector_address(path, platform, nm, name):
    if platform == "macos":
        path_map = path.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", path_map, re.M))
        records = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                             + re.escape(name) + r"$", path_map, re.M)
        addresses = [addr for addr, owner in records
                     if Path(objects.get(owner, "")).name == "qclose-test.o"]
    else:
        symbols = subprocess.check_output([nm, "--defined-only", str(path)], text=True)
        addresses = re.findall(r"^([0-9a-fA-F]+)\s+[tT]\s+" + re.escape(name) + r"$",
                               symbols, re.M)
    if len(addresses) != 1:
        raise ValueError(f"{path}: expected one vector image definition of {name}")
    return int(addresses[0], 16)


def check_nested(path, isa, close, event, images, objdump):
    site, resume, delta = NESTED[isa]
    if event != close + delta:
        raise ValueError(f"{path}: wrong QEvent placement for {CLOSE}")
    image, reservation = bytes(images["close"]), bytes(images["event"])
    for address, expected in ((close, image), (event, reservation)):
        if text_bytes(path, address, len(expected), objdump) != expected:
            raise ValueError(f"{path}: incorrect image bytes at {address:#x}")
    listing = disassembly(path, objdump, isa, f"--start-address={close:#x}",
                          f"--stop-address={close + len(image):#x}")
    calls = [(address - close, int(match[1], 16)) for address, _, op in listing
             if (match := CALL.match(op))]
    if calls != [(site, event)] or not any(address == close + resume for address, _, _ in listing):
        raise ValueError(f"{path}: wrong QClose call or return edge")
    return {"offset": site, "resume": resume, "event_delta": delta}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--runner", type=Path)
    parser.add_argument("--vectors-runner", type=Path, required=True)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    system, isa = args.target.split("-", 1)
    runner = args.runner or ROOT / "build" / args.target / ("runner.exe" if system == "windows" else "runner")
    models = json.loads(args.model.read_text())
    if set(models) != {"x86_64", "arm64", "riscv64"} or set(models[isa]) != {"close", "event"}:
        raise ValueError("expected QClose and QEvent instruction images for three ISAs")
    model = models[isa]
    size = len(model["close"])
    close = linked_address(runner, args.target, size, args.nm, CLOSE)
    event = linked_address(runner, args.target, len(model["event"]), args.nm, EVENT)
    nested = check_nested(runner, isa, close, event, model, args.objdump)
    listing = disassembly(runner, args.objdump, isa)
    callers = check_callers(runner, args.target, isa, close, size, listing, args.nm)
    vector = args.vectors_runner
    vector_close = vector_address(vector, system, args.nm, CLOSE)
    vector_event = vector_address(vector, system, args.nm, EVENT)
    check_nested(vector, isa, vector_close, vector_event, model, args.objdump)
    entry = vector_address(vector, system, args.nm, "_test_qclose" if system == "macos" else "test_qclose")
    vector_rows = disassembly(vector, args.objdump, isa, f"--start-address={entry:#x}",
                              f"--stop-address={entry + 8:#x}")
    if not vector_rows or vector_rows[0][0] != entry:
        raise ValueError(f"{vector}: direct vector entry missing")
    transfer = re.match(r"^(?:b|j|jmpq?) (0x[0-9a-f]+)(?:\s|$)", vector_rows[0][2])
    if not transfer or int(transfer[1], 16) != vector_close:
        raise ValueError(f"{vector}: direct vector entry fails to tail-branch to {CLOSE}")
    print(json.dumps({
        "target": args.target, "address": close, "entry": CLOSE, "nested": nested, "callers": callers,
        "image_sha256": hashlib.sha256(bytes(model["close"])).hexdigest(),
        "callee_image_sha256": hashlib.sha256(bytes(model["event"])).hexdigest(),
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "vectors_sha256": hashlib.sha256(vector.read_bytes()).hexdigest(),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
