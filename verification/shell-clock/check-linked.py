#!/usr/bin/env python3
"""Check the clock and entropy sampler against its Lean image and named OS boundaries."""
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
mac = runpy.run_path(str(root / "verification/shell-prepare/check-linked.py"))
win = runpy.run_path(str(root / "verification/shell-nonblock/check-linked.py"))
symbol = win["symbol"]

imports = runpy.run_path(str(root / "verification/shell-poll/check-linked.py"))["import_slot"]

LAYOUTS = {
    "linux-arm64": ([4] * 36, [16, 80, 112]),
    "linux-x86_64": ([3, 5, 4, 5, 2, 3, 2, 4, 5, 3, 3, 4, 2, 5, 3, 3, 4, 2, 3, 3, 2, 4, 5, 2, 3, 2, 4, 4, 4, 5, 2, 5, 2, 4, 2, 2, 1, 5, 1], [17, 79, 110]),
    "macos-arm64": ([4] * 29, [16, 52, 88]),
    "macos-x86_64": ([4, 5, 5, 5, 3, 2, 5, 2, 5, 3, 4, 2, 3, 3, 5, 5, 3, 2, 5, 2, 5, 3, 4, 4, 5, 5, 2, 2, 2, 2, 5, 4, 1], [14, 56, 94]),
    "windows-arm64": ([4] * 49, [16, 32, 104, 168]),
    "windows-x86_64": ([4, 5, 4, 5, 2, 6, 5, 4, 5, 2, 2, 5, 4, 5, 3, 4, 4, 2, 5, 3, 3, 4, 5, 5, 4, 10, 3, 2, 5, 3, 4, 2, 4, 6, 6, 5, 2, 2, 2, 2, 5, 4, 1], [13, 35, 86, 145]),
    "linux-riscv64": ([4] * 34, [16, 76, 108]),
}


def check(target, runner, objdump, nm, readobj, model, shell_object):
    system, isa = target.split("-", 1)
    arm = isa == "arm64"
    darwin = system == "macos"
    names = run(nm, "--defined-only", str(runner))
    key = "libp2p_shell_clock"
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
    if system == "linux":
        trap = bytes.fromhex({"arm64": "010000d4", "riscv64": "73000000", "x86_64": "0f05"}[isa])
        if any(not raw[at:].startswith(trap) for at in offsets):
            raise ValueError("missing Linux clock or entropy trap")
    size = 4 if arm else 5
    apis = {"macos": ["_clock_gettime_nsec_np", "_clock_gettime_nsec_np", "_getentropy"],
            "windows": ["QueryPerformanceCounter", "QueryPerformanceFrequency",
                        "GetSystemTimeAsFileTime", "BCryptGenRandom"]}
    for offset, api in zip(offsets, apis.get(system, [])):
        dest = call_target(isa, start + offset, raw[offset:offset + size])
        if darwin:
            entry, slot = mac["callee"]["imports"](objdump, runner, api)
            veneer = start + len(raw) + (size if api == "_getentropy" else 0)
            if dest != veneer:
                raise ValueError(f"wrong {api} veneer")
            jump = code(veneer, [size])
            if arm:
                delta = int.from_bytes(jump, "little") - 0x14000000
                if not 0 <= delta < 1 << 26:
                    raise ValueError(f"expected B to {api} stub")
                dest = veneer + 4 * (delta if delta < 1 << 25 else delta - (1 << 26))
            else:
                if jump[0] != 0xe9:
                    raise ValueError(f"expected JMP to {api} stub")
                dest = veneer + 5 + int.from_bytes(jump[1:], "little", signed=True)
            thunk = mac["thunk"]
        else:
            entry = symbol(names, api)
            slot = symbol(names, "__imp_" + api)
            imports(readobj, runner, slot, "bcrypt" if api == "BCryptGenRandom" else "kernel32", api)
            thunk = win["thunk"]
        if dest != entry or thunk(isa, entry, code(entry, [4, 4, 4] if arm else [6])) != slot:
            raise ValueError(f"unresolved {api} boundary")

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
