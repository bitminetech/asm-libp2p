#!/usr/bin/env python3
"""Bind OnSent and its nested Conn and Slot invocations to the production and direct-vector images."""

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

SENT = "libp2p_on_sent"
CONN = "libp2p_conn"
SLOT = "libp2p_slot"
DISPATCH = "libp2p_event"
CALL = re.compile(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?:\s|$)")
EDGE = re.compile(r"^(?:callq?|bl|b[a-z.]*|j[a-z.]*|cbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
NESTED = {
    "x86_64": ((23, 28, -27568), (48, 53, -64)),
    "arm64": ((20, 24, -26480), (40, 44, -80)),
    "riscv64": ((12, 16, -18496), (28, 32, -80)),
}
DISPATCHER = {
    "x86_64": (85, 90, 0x5f, 0x18d, "4883ec08", "4883f805 7510 4889fe 4c89ff", "e92e010000"),
    "arm64": (124, 128, 0x84, 0x1d8, "a9ba7bfd", "f100153f 540000a1 aa0003e1 aa1b03e0", "14000056"),
    "riscv64": (100, 104, 0x6a, 0x16a, "7159", "4315 00659763 85aa 8566", "a209"),
}


def check_dispatch(path, target, isa, sent, size, objdump, nm):
    start = linked_address(path, target, 1, nm, DISPATCH)
    call, resume, other, loop, prologue, setup, after = DISPATCHER[isa]
    listing = disassembly(path, objdump, isa)
    indices = {addr: index for index, (addr, _, _) in enumerate(listing)}
    pre = setup.split()
    marks = indices[start + call]
    if listing[indices[start]][1] != prologue:
        raise ValueError(f"{path}: wrong dispatcher stack frame")
    if [row[1] for row in listing[marks-len(pre):marks]] != pre:
        raise ValueError(f"{path}: wrong SENT selection or state/event setup")
    miss = EDGE.match(listing[marks-3][2])
    edge = CALL.match(listing[marks][2])
    addr, code, op = listing[marks+1]
    continuation = EDGE.match(op)
    if (not miss or int(miss[1], 16) != start + other
            or not edge or int(edge[1], 16) != sent
            or addr != start + resume or code != after or not continuation
            or int(continuation[1], 16) != start + loop):
        raise ValueError(f"{path}: wrong SENT dispatcher or continuation edge")
    incoming = [pc for pc, _, op in listing
                if (match := EDGE.match(op)) and sent <= int(match[1], 16) < sent+size
                and not sent <= pc < sent+size]
    if incoming != [start + call]:
        raise ValueError(f"{path}: unexpected transfers into {SENT}: {incoming}")
    return {"caller": DISPATCH, "call": call, "resume": resume, "continue": loop}


def vector_address(path, platform, nm, name):
    if platform == "macos":
        path_map = path.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", path_map, re.M))
        records = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                             + re.escape(name) + r"$", path_map, re.M)
        addresses = [addr for addr, owner in records
                     if Path(objects.get(owner, "")).name == "on-sent-test.o"]
    else:
        symbols = subprocess.check_output([nm, "--defined-only", str(path)], text=True)
        addresses = re.findall(r"^([0-9a-fA-F]+)\s+[tT]\s+" + re.escape(name) + r"$",
                               symbols, re.M)
    if len(addresses) != 1:
        raise ValueError(f"{path}: expected one vector image definition of {name}")
    return int(addresses[0], 16)


def check_nested(path, isa, addresses, models, objdump):
    names = (SENT, CONN, SLOT)
    for symbol in names:
        address, image = addresses[symbol], bytes(models[symbol])
        if text_bytes(path, address, len(image), objdump) != image:
            raise ValueError(f"{path}: wrong exact image for {symbol} at {address:#x}")
    sites = []
    for symbol, callee, (site, resume, delta) in zip(names, names[1:], NESTED[isa]):
        address, target = addresses[symbol], addresses[callee]
        if target != address + delta:
            raise ValueError(f"{path}: wrong placement of {callee} from {symbol}")
        listing = disassembly(path, objdump, isa, f"--start-address={address:#x}",
                              f"--stop-address={address + len(models[symbol]):#x}")
        calls = [(pc - address, int(match[1], 16)) for pc, _, op in listing if (match := CALL.match(op))]
        if calls != [(site, target)] or not any(pc == address + resume for pc, _, _ in listing):
            raise ValueError(f"{path}: wrong {symbol} to {callee} call or return edge")
        sites.append({"caller": symbol, "callee": callee, "call": site, "resume": resume, "delta": delta})
    return sites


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
    suffix = ".exe" if system == "windows" else ""
    runner = args.runner or ROOT / "build" / args.target / f"runner{suffix}"
    models = json.loads(args.model.read_text())
    names = (SENT, CONN, SLOT)
    if set(models) != {"x86_64", "arm64", "riscv64"} or any(set(v) != set(names) for v in models.values()):
        raise ValueError("expected OnSent, Conn and Slot instruction images for all three ISAs")
    model = models[isa]
    addresses = {name: linked_address(runner, args.target, len(model[name]), args.nm, name) for name in names}
    nested = check_nested(runner, isa, addresses, model, args.objdump)
    caller = check_dispatch(runner, args.target, isa, addresses[SENT], len(model[SENT]), args.objdump, args.nm)
    vector = args.vectors_runner
    vector_addresses = {name: vector_address(vector, system, args.nm, name) for name in names}
    check_nested(vector, isa, vector_addresses, model, args.objdump)
    entry = vector_address(vector, system, args.nm, "_test_on_sent" if system == "macos" else "test_on_sent")
    rows = disassembly(vector, args.objdump, isa, f"--start-address={entry:#x}",
                       f"--stop-address={entry+8:#x}")
    transfer = EDGE.match(rows[0][2]) if rows and rows[0][0] == entry else None
    if not transfer or int(transfer[1], 16) != vector_addresses[SENT]:
        raise ValueError(f"{vector}: direct vector entry fails to tail-branch to {SENT}")
    print(json.dumps({
        "target": args.target, "entry": SENT, "address": addresses[SENT],
        "nested": nested, "caller": caller,
        "image_sha256": {name: hashlib.sha256(bytes(model[name])).hexdigest() for name in names},
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "vectors_sha256": hashlib.sha256(vector.read_bytes()).hexdigest(),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
