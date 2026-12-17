#!/usr/bin/env python3
"""Check the complete shell initializer and both direct callee destinations."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import runpy
from pathlib import Path

root = Path(__file__).resolve().parents[2]
shared = runpy.run_path(str(root / "tests/runner/check_yamux_linked_images.py"))
call_target = runpy.run_path(str(root / "verification/mplex-header/check-linked.py"))["call_target"]

run = shared["run"]
instructions = shared["instructions"]
symbol = runpy.run_path(str(root / "verification/shell-nonblock/check-linked.py"))["symbol"]

LAYOUTS = {
    "linux-arm64": ([4] * 42, [16]),
    "macos-arm64": ([4] * 42, [16]),
    "linux-x86_64": ([4, 5, 3, 5, 3, 6, 5, 5, 3, 4, 2, 7, 4, 5, 3, 4, 4, 2, 5, 5, 5, 5, 5, 2, 4, 4, 4, 4, 4, 4, 4, 3, 3, 4, 4, 3, 4, 2, 4, 4, 1], [12]),
    "macos-x86_64": ([4, 5, 3, 5, 3, 6, 5, 5, 3, 4, 2, 7, 4, 5, 3, 4, 4, 2, 5, 5, 5, 5, 5, 2, 4, 4, 4, 4, 4, 4, 4, 3, 3, 4, 4, 3, 4, 2, 4, 4, 1], [12]),
    "windows-arm64": ([4] * 43, [16, 160]),
    "windows-x86_64": ([4, 5, 3, 5, 3, 6, 5, 5, 3, 4, 2, 7, 4, 5, 3, 4, 4, 2, 5, 5, 5, 5, 5, 2, 4, 4, 4, 4, 4, 4, 4, 3, 3, 4, 4, 3, 4, 2, 4, 5, 5, 4, 1], [12, 161]),
    "linux-riscv64": ([4] * 42, [16]),
}


def check(target, runner, objdump, nm, readobj, model, shell_object):
    system, isa = target.split("-", 1)
    darwin = system == "macos"
    names = run(nm, "--defined-only", str(runner))
    key = "libp2p_shell_init"
    prefix = "_" if darwin else ""
    start = symbol(names, prefix + key)
    relocations = shared["relocation_addresses"](system, runner, objdump, readobj)
    raw = bytes(json.loads(model.read_text())[target])

    def code(at, widths):
        end = at + sum(widths)
        listing = run(objdump, "-dr", f"--start-address={at:#x}",
                      f"--stop-address={end:#x}", str(runner))
        if re.search(r"\bIMAGE_REL_[A-Z0-9_]+\b", listing):
            raise ValueError("unresolved text relocation")
        rows = list(instructions(listing, isa))
        if [len(data) for _, data, _, _ in rows] != widths:
            raise ValueError(f"{runner}: instruction boundaries changed at {at:#x}")
        if any(at < p + 8 and p < end for p in relocations):
            raise ValueError("runtime relocation overlaps verified code")
        data = bytearray()
        for pc, octets, _, _ in rows:
            if pc != at + len(data):
                raise ValueError("noncontiguous code")
            data.extend(octets)
        return bytes(data)

    widths, offsets = LAYOUTS[target]
    if code(start, widths) != raw:
        raise ValueError(f"{runner}: linked {key} differs from the pinned model")
    callees = ["libp2p_shell_layout"]
    if system == "windows":
        callees.append("libp2p_shell_wsa_start")
    size = 5 if isa == "x86_64" else 4
    if len(offsets) != len(callees):
        raise ValueError("unexpected call count")
    for offset, callee in zip(offsets, callees):
        dest = call_target(isa, start + offset, raw[offset:offset + size])
        if dest != symbol(names, prefix + callee + "_probe"):
            raise ValueError(f"{runner}: wrong target for {callee}")
        if darwin:
            if shell_object is None:
                raise ValueError("missing Mach-O shell object")
            local = run(nm, "--defined-only", str(shell_object))
            if symbol(local, callee) != symbol(local, prefix + callee + "_probe"):
                raise ValueError("Mach-O probe alias changed")
        elif symbol(names, callee) != dest:
            raise ValueError("callee probe alias changed")
    digest = hashlib.sha256(runner.read_bytes()).hexdigest()
    print(f"{target} {key} {start:#x}..{start + len(raw):#x} sha256 {digest}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("target", choices=sorted({key for key in LAYOUTS}))
    parser.add_argument("runner", type=Path)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--readobj", default="llvm-readobj")
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--shell-object", type=Path)
    args = parser.parse_args()
    check(args.target, args.runner, args.objdump, args.nm, args.readobj, args.model, args.shell_object)


if __name__ == "__main__":
    main()
