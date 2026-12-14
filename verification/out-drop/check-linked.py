#!/usr/bin/env python3
"""Bind OutDrop and its nested forward Copy invocation to the production and direct-vector images."""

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

OUT_DROP = "libp2p_out_drop"
COPY = "libp2p_copy"
DRAIN = "libp2p_drain_conn"
CALL = re.compile(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?:\s|$)")
EDGE = re.compile(r"^(?:callq?|bl|b[a-z.]*|j[a-z.]*|cbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
NESTED = {
    "x86_64": ((94, 99, -47888),),
    "arm64": ((72, 76, -46512),),
    "riscv64": ((54, 58, -34976),),
}
DRAIN_FRAMES = {
    "x86_64": "53 55 4154 4155 4156 4157 4881ecd8000000",
    "arm64": "a9af7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb",
    "riscv64": "712d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee",
}
DRAIN_EDGES = {
    "x86_64": (
        ("raw", 0x234, 0x239, "4c8b6c2408 488d7c2408 488db398000000", "48c7835806000000000000"),
        ("plaintext", 0x3ce, 0x3d3, "4889f8 488d7c2408 488db398000000", "837b0406"),
    ),
    "arm64": (
        ("raw", 0x214, 0x218, "aa1803f6 f90033f8 910183e0 91026261", "f9032e7f"),
        ("plaintext", 0x384, 0x388, "f90033f8 910183e0 91026261", "b9400669 7100193f"),
    ),
    "riscv64": (
        ("raw", 0x15e, 0x162, "8a62 f8e2 1888 09848593", "6404bc23"),
        ("plaintext", 0x238, 0x23c, "f8e2 1888 09848593", "0044e283 4319"),
    ),
}


def check_drain(path, target, isa, drop, size, objdump, nm):
    entry = linked_address(path, target, 1, nm, DRAIN)
    listing = disassembly(path, objdump, isa)
    indices = {address: i for i, (address, _, _) in enumerate(listing)}
    first = indices[entry]
    prologue = DRAIN_FRAMES[isa].split()
    if [row[1] for row in listing[first:first+len(prologue)]] != prologue:
        raise ValueError(f"{path}: wrong drain frame")
    edges = []
    for route, call, resume, setup, after in DRAIN_EDGES[isa]:
        at = indices[entry + call]
        setup, after = setup.split(), after.split()
        if [row[1] for row in listing[at-len(setup):at]] != setup:
            raise ValueError(f"{path}: wrong {route} count or state argument")
        edge = CALL.match(listing[at][2])
        if (not edge or int(edge[1], 16) != drop or listing[at+1][0] != entry + resume
                or [row[1] for row in listing[at+1:at+1+len(after)]] != after):
            raise ValueError(f"{path}: wrong {route} call or return edge")
        edges.append({"caller": DRAIN, "path": route, "call": call, "resume": resume,
                      "setup": setup, "continuation": after})
    incoming = [pc for pc, _, op in listing if (match := EDGE.match(op))
                and drop <= int(match[1], 16) < drop+size and not drop <= pc < drop+size]
    if incoming != [entry + e["call"] for e in edges]:
        raise ValueError(f"{path}: unexpected transfers into {OUT_DROP}: {incoming}")
    return edges


def vector_address(path, platform, nm, name):
    if platform == "macos":
        path_map = path.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", path_map, re.M))
        records = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                             + re.escape(name) + r"$", path_map, re.M)
        addresses = [addr for addr, owner in records
                     if Path(objects.get(owner, "")).name == "out-drop-test.o"]
    else:
        symbols = subprocess.check_output([nm, "--defined-only", str(path)], text=True)
        addresses = re.findall(r"^([0-9a-fA-F]+)\s+[tT]\s+" + re.escape(name) + r"$",
                               symbols, re.M)
    if len(addresses) != 1:
        raise ValueError(f"{path}: expected one vector image definition of {name}")
    return int(addresses[0], 16)



def check_nested(path, isa, addresses, models, objdump):
    names = (OUT_DROP, COPY)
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
    names = (OUT_DROP, COPY)
    if set(models) != {"x86_64", "arm64", "riscv64"} or any(set(v) != set(names) for v in models.values()):
        raise ValueError("expected OutDrop and Copy instruction images for all three ISAs")
    model = models[isa]
    addresses = {OUT_DROP: linked_address(runner, args.target, len(model[OUT_DROP]), args.nm, OUT_DROP)}
    if args.target == "macos-arm64":
        copy_tools = runpy.run_path(str(ROOT / "verification/copy/check-linked.py"))
        addresses[COPY] = copy_tools["macos_arm64_address"](runner, len(model[COPY]))
    else:
        addresses[COPY] = linked_address(runner, args.target, len(model[COPY]), args.nm, COPY)
    nested = check_nested(runner, isa, addresses, model, args.objdump)
    caller = check_drain(runner, args.target, isa, addresses[OUT_DROP], len(model[OUT_DROP]), args.objdump, args.nm)
    vector = args.vectors_runner
    vector_addresses = {name: vector_address(vector, system, args.nm, name) for name in names}
    check_nested(vector, isa, vector_addresses, model, args.objdump)
    entry = vector_address(vector, system, args.nm, "_test_out_drop" if system == "macos" else "test_out_drop")
    rows = disassembly(vector, args.objdump, isa, f"--start-address={entry:#x}",
                       f"--stop-address={entry+8:#x}")
    transfer = EDGE.match(rows[0][2]) if rows and rows[0][0] == entry else None
    if not transfer or int(transfer[1], 16) != vector_addresses[OUT_DROP]:
        raise ValueError(f"{vector}: direct vector entry fails to tail-branch to {OUT_DROP}")
    print(json.dumps({
        "target": args.target, "entry": OUT_DROP, "address": addresses[OUT_DROP],
        "nested": nested, "caller": caller,
        "image_sha256": {name: hashlib.sha256(bytes(model[name])).hexdigest() for name in names},
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "vectors_sha256": hashlib.sha256(vector.read_bytes()).hexdigest(),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
