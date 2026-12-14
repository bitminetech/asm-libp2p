#!/usr/bin/env python3
"""Check AppStream, its nested calls, and all three application event entry edges."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
stream = runpy.run_path(str(HERE.parent / "stream" / "check-linked.py"))
shared = runpy.run_path(str(HERE.parent / "qevent" / "check-linked.py"))
relocation = stream["RELOCATION"]
TARGETS = shared["TARGETS"]
APP = "libp2p_app_stream"
STREAM = "libp2p_stream"
SLOT = "libp2p_slot"
CALLERS = {f"libp2p_on_stream_{name}" for name in ("write", "close", "reset")}
CALL_WIDTH = {"arm64": 4, "riscv64": 4, "x86_64": 5}


def transfer(op, pattern):
    match = pattern.match(op)
    if match is None:
        return None
    mnemonic, addr = match.groups()
    mnemonic = {"callq": "call", "jmpq": "jmp"}.get(mnemonic, mnemonic)
    return mnemonic, int(addr, 16)


def check_callers(runner, isa, listing, symbol, app, app_extent):
    reviewed = json.loads((HERE / "callers.json").read_text())[isa]
    if set(reviewed) != CALLERS:
        raise ValueError("missing required AppStream caller frame")
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    checked_calls = set()
    for caller, frame in reviewed.items():
        codes = frame["code"]
        extent = sum(int(code[1:]) if code.startswith("?") else len(code) // 2 for code in codes)
        start = symbol(caller, extent)
        first = positions[start]
        instructions = listing[first:first + len(codes)]
        if len(instructions) != len(codes):
            raise ValueError(f"{caller}: incomplete caller frame in {runner}")
        calls = {offset: (mnemonic, destination) for offset, mnemonic, destination in frame["calls"]}
        for (address, raw, op), pinned in zip(instructions, codes):
            offset = address - start
            if pinned.startswith("?"):
                expected, destination = calls.pop(offset)
                target = symbol(destination)
                encoded = bytes.fromhex(raw)
                if isa != "x86_64":
                    encoded = encoded[::-1]
                if (len(encoded) != int(pinned[1:]) or
                        transfer(op, shared["BRANCH"]) != (expected, target) or
                        relocation["call_target"](isa, address, encoded) != target):
                    raise ValueError(f"{caller}+{offset:#x}: incorrect direct edge in {runner}")
                if destination == APP:
                    checked_calls.add(address)
            elif raw != pinned:
                raise ValueError(f"{caller}+{offset:#x}: expected {pinned}, found {raw}")
        if calls:
            raise ValueError(f"{caller}: missing checked direct edges")
        for offset, mnemonic, destination in frame["local"]:
            if transfer(listing[positions[start + offset]][2], shared["LOCAL"]) != (mnemonic, start + destination):
                raise ValueError(f"{caller}+{offset:#x}: incorrect local branch in {runner}")
    reached = set()
    for address, _, op in listing:
        edge = transfer(op, shared["LOCAL"])
        if edge and edge[0].startswith(("b", "j", "call")):
            if app <= edge[1] < app + app_extent and not app <= address < app + app_extent:
                reached.add(address)
    if checked_calls != reached:
        raise ValueError(f"{runner}: unaccounted edges into AppStream: {sorted(checked_calls ^ reached)}")
    return sorted(checked_calls)


def vector_symbol(runner, system, nm):
    if system != "macos":
        return lambda name, _=1: shared["vector_address"](runner, system, nm, name)
    link_map = runner.with_suffix(".map").read_text()
    objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", link_map, re.M))

    def lookup(name, _=1):
        link_name = "_test_app_stream" if name == "test_app_stream" else name
        entries = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+" +
                             re.escape(link_name) + r"$", link_map, re.M)
        if len(entries) != 1 or Path(objects.get(entries[0][1], "")).name != "app-stream-test.o":
            raise ValueError(f"{runner}: missing checked definition of {name}")
        return int(entries[0][0], 16)

    return lookup


def check_images(runner, isa, models, objdump, symbol):
    regions = []
    calls = []
    for name, entry in models.items():
        expected = bytearray(entry["bytes"])
        address = symbol(name, len(expected))
        alignment = {"arm64": 4, "x86_64": 1, "riscv64": 2}[isa]
        if address % alignment:
            raise ValueError(f"{runner}: misaligned {name} entry")
        if "call" in entry:
            offset, callee, delta = entry["call"]
            width = CALL_WIDTH[isa]
            old = expected[offset:offset + width]
            site = address + offset
            target = symbol(callee)
            if relocation["call_target"](isa, site, old) != address + delta:
                raise ValueError(f"{name}: independent image call has unexpected displacement")
            expected[offset:offset + width] = relocation["encode_call"](isa, site, target)
            calls.append((site, target, width))
        actual = shared["text_bytes"](runner, address, len(expected), objdump)
        if actual != expected:
            raise ValueError(f"{runner}: exact image differs for {name}")
        regions.append((address, address + len(actual)))
    ordered = sorted(regions)
    if any(end > following for (_, end), (following, _) in zip(ordered, ordered[1:])):
        raise ValueError(f"{runner}: proof images overlap")
    for site, target, width in calls:
        if relocation["call_target"](isa, site, shared["text_bytes"](runner, site, width, objdump)) != target:
            raise ValueError(f"{runner}: linked call at {site:#x} misses proved callee")
    return calls


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--runner", type=Path, required=True)
    parser.add_argument("--vectors-runner", type=Path, required=True)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    system, isa = args.target.split("-", 1)
    models = json.loads(args.model.read_text())[isa]
    if set(models) != {APP, STREAM, SLOT}:
        raise ValueError("AppStream model must name the complete linked call chain")

    def symbol(name, width=1):
        return shared["linked_address"](args.runner, args.target, width, args.nm, name)

    app_width = len(models[APP]["bytes"])
    ordinary = check_images(args.runner, isa, models, args.objdump, symbol)
    listing = shared["disassembly"](args.runner, args.objdump, isa)
    callers = check_callers(args.runner, isa, listing, symbol, symbol(APP, app_width), app_width)
    vector = vector_symbol(args.vectors_runner, system, args.nm)
    direct = check_images(args.vectors_runner, isa, models, args.objdump, vector)
    entry = vector("test_app_stream")
    top = vector(APP)
    offset = entry + (5 if isa == "x86_64" else 4)
    instruction, = shared["disassembly"](args.vectors_runner, args.objdump, isa,
                                         f"--start-address={entry:#x}", f"--stop-address={offset:#x}")
    jump = {"arm64": "b", "x86_64": "jmp", "riscv64": "j"}[isa]
    if transfer(instruction[2], shared["LOCAL"]) != (jump, top):
        raise ValueError(f"{args.vectors_runner}: direct vectors miss the checked entry")
    print(json.dumps({
        "target": args.target, "callers": callers, "ordinary_nested_calls": ordinary,
        "vector_nested_calls": direct, "runner_sha256": sha256(args.runner.read_bytes()).hexdigest(),
        "vectors_sha256": sha256(args.vectors_runner.read_bytes()).hexdigest(),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
