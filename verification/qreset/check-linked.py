#!/usr/bin/env python3
"""Check the composed QReset/QEvent image and all linked reset caller instructions."""

import argparse
import hashlib
import json
import re
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
shared = runpy.run_path(str(HERE.parent / "qevent" / "check-linked.py"))
TARGETS = shared["TARGETS"]
linked_address = shared["linked_address"]
text_bytes = shared["text_bytes"]
disassembly = shared["disassembly"]
branch_pattern = shared["BRANCH"]
local_pattern = shared["LOCAL"]

RESET = "libp2p_qreset"
RESERVE = "libp2p_qevent"
CALLS = {"call", "callq", "bl", "jal"}
CALL_SITE = {"x86_64": 45, "arm64": 36, "riscv64": 26}
EXPECTED_CALLERS = {"libp2p_q_opened", "libp2p_q_reset", "libp2p_quic_emit"}


def transfer(operation, pattern):
    match = pattern.match(operation)
    return (("call" if match[1] == "callq" else "jmp" if match[1] == "jmpq" else match[1]), int(match[2], 16)) if match else None


def check_frames(runner, isa, listing, symbol, qreset, extent):
    frames = json.loads((HERE / "callers.json").read_text())[isa]
    if set(frames) != EXPECTED_CALLERS:
        raise ValueError("expected all three original QReset caller frames")
    positions = {p: i for i, (p, _, _) in enumerate(listing)}
    checked_sites = set()
    for caller, frame in frames.items():
        codes = frame["code"]
        width = sum(int(code[1:]) if code.startswith("?") else len(code)//2 for code in codes)
        start = symbol(caller, width)
        rows = listing[positions[start]:positions[start] + len(codes)]
        edges = {off: (mnemonic, destination) for off, mnemonic, destination in frame["calls"]}
        if len(rows) != len(codes):
            raise ValueError(f"{runner}: incomplete frame for {caller}")
        for (address, raw, operation), pinned in zip(rows, codes):
            offset = address - start
            if pinned.startswith("?"):
                expected_op, destination = edges.pop(offset)
                if (len(raw) != 2*int(pinned[1:]) or
                        transfer(operation, branch_pattern) != (expected_op, symbol(destination))):
                    raise ValueError(f"{runner}: wrong resolved call at {caller}+{offset:#x}")
                if destination == RESET:
                    checked_sites.add(address)
            elif raw != pinned:
                raise ValueError(f"{runner}: {caller}+{offset:#x} expected {pinned}, found {raw}")
        if edges:
            raise ValueError(f"{runner}: missing call instructions in {caller}")
        for offset, mnemonic, destination in frame["local"]:
            row = listing[positions[start + offset]]
            if transfer(row[2], local_pattern) != (mnemonic, start + destination):
                raise ValueError(f"{runner}: wrong branch at {caller}+{offset:#x}")
    reached = set()
    for address, _, operation in listing:
        target = transfer(operation, local_pattern)
        if target and target[0].startswith(("b", "j", "call")):
            if qreset <= target[1] < qreset + extent and not qreset <= address < qreset + extent:
                reached.add(address)
    if reached != checked_sites:
        raise ValueError(f"{runner}: unaccounted QReset edges {sorted(reached ^ checked_sites)}")
    return sorted(checked_sites)


def check_images(runner, isa, reset_bytes, reserve_bytes, objdump, entry, leaf):
    for address, expected, name in ((entry, reset_bytes, RESET), (leaf, reserve_bytes, RESERVE)):
        if text_bytes(runner, address, len(expected), objdump) != expected:
            raise ValueError(f"{runner}: wrong {name} image bytes at {address:#x}")
    call_pc = entry + CALL_SITE[isa]
    instruction, = disassembly(runner, objdump, isa, f"--start-address={call_pc:#x}",
                              f"--stop-address={call_pc + (5 if isa == 'x86_64' else 4):#x}")
    call = transfer(instruction[2], branch_pattern)
    if instruction[0] != call_pc or not call or call[0] not in CALLS or call[1] != leaf:
        raise ValueError(f"{runner}: QReset call does not resolve to the checked QEvent entry")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--runner", type=Path, required=True)
    parser.add_argument("--vectors-runner", type=Path, required=True)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    system, isa = args.target.split("-", 1)
    model = json.loads(args.model.read_text())
    reset_bytes = bytes(model[isa]["reset"])
    reserve_bytes = bytes(model[isa]["reserve"])

    def symbol(name, width=1):
        return linked_address(args.runner, args.target, width, args.nm, name)

    reset = symbol(RESET, len(reset_bytes))
    reserve = symbol(RESERVE, len(reserve_bytes))
    check_images(args.runner, isa, reset_bytes, reserve_bytes, args.objdump, reset, reserve)
    listing = disassembly(args.runner, args.objdump, isa)
    frames = check_frames(args.runner, isa, listing, symbol, reset, len(reset_bytes))

    vector_address = shared["vector_address"]
    if system == "macos":
        # Verify the matched definitions belong to the direct-vector assembly object.
        listing_text = args.vectors_runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", listing_text, re.M))

        def lookup(name):
            refs = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+" +
                              re.escape(name) + r"$", listing_text, re.M)
            if len(refs) != 1 or Path(objects.get(refs[0][1], "")).name != "qreset-test.o":
                raise ValueError(f"{args.vectors_runner}: missing checked definition of {name}")
            return int(refs[0][0], 16)
    else:
        def lookup(name):
            return vector_address(args.vectors_runner, system, args.nm, name)

    vector_reset = lookup(RESET)
    vector_reserve = lookup(RESERVE)
    check_images(args.vectors_runner, isa, reset_bytes, reserve_bytes, args.objdump, vector_reset, vector_reserve)
    start = lookup("_test_qreset" if system == "macos" else "test_qreset")
    first = disassembly(args.vectors_runner, args.objdump, isa, f"--start-address={start:#x}",
                        f"--stop-address={start + 8:#x}")[0]
    edge = transfer(first[2], branch_pattern)
    if first[0] != start or not edge or edge[0] not in {"jmp", "b", "j"} or edge[1] != vector_reset:
        raise ValueError(f"{args.vectors_runner}: direct vectors must enter the checked QReset image")

    print(json.dumps(dict(
        target=args.target, address=reset, qevent_address=reserve,
        qevent_call_site=reset + CALL_SITE[isa], caller_edge_addresses=frames,
        reset_sha256=hashlib.sha256(reset_bytes).hexdigest(),
        reservation_sha256=hashlib.sha256(reserve_bytes).hexdigest(),
        runner_sha256=hashlib.sha256(args.runner.read_bytes()).hexdigest(),
        vectors_sha256=hashlib.sha256(args.vectors_runner.read_bytes()).hexdigest(),
    ), sort_keys=True))


if __name__ == "__main__":
    main()
