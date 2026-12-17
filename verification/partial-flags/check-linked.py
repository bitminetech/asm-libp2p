#!/usr/bin/env python3
"""Bind the reviewed leaf and six incoming calls to the linked images."""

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
ENTRY = "libp2p_partial_flags"
BRANCH = re.compile(r"^(callq?|bl|jal|j|jmpq?|b) (?:ra, )?(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {'arm64': 24, 'x86_64': 20, 'riscv64': 27}

# Callee arguments, frame allocation and the first result consumer.
CALLS = {
    'arm64': (
        ('libp2p_rpc_partial', 816, 208, 504, 'a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10a83ff', 'f9006be0 f9006fe1 aa1b03e0 910343e1 910383e2', 'f94073e0 f90043e0'),
        ('libp2p_wants_partial', 128, 96, 52, 'a9b87bfd', 'f90033e0 f90037e1 aa1b03e0 910183e1 9101c3e2', 'f9403be0 aa0003f4'),
        ('libp2p_sends_partial', 128, 96, 52, 'a9b87bfd', 'f90033e0 f90037e1 aa1b03e0 910183e1 9101c3e2', 'f9403be0 d341fc14'),
        ('libp2p_on_partial_peers', 608, 272, 432, 'a9ba7bfd', 'f9008be0 f9008fe1 aa1b03e0 910443e1 910483e2', 'f94093e0 92400000'),
        ('libp2p_on_partial_peers', 608, 272, 728, 'a9ba7bfd', 'f9008be0 f9008fe1 aa1b03e0 910443e1 910483e2', 'f94093e0 f9000740'),
        ('libp2p_on_partial_send', 416, 96, 324, 'a9a67bfd', 'f90033e0 f90037e1 aa1b03e0 910183e1 9101c3e2', 'f9403be0 92400015'),
    ),
    'x86_64': (
        ('libp2p_rpc_partial', 664, 144, 699, '4881ec98020000', '4889bc2490000000 4889b42498000000 4c89ff 488db42490000000 488d9424a0000000', '488b8424a0000000 4889442440'),
        ('libp2p_wants_partial', 72, 32, 40, '4883ec48', '48897c2420 4889742428 4c89ff 488d742420 488d542430', '488b442430 4889c5'),
        ('libp2p_sends_partial', 72, 32, 40, '4883ec48', '48897c2420 4889742428 4c89ff 488d742420 488d542430', '488b442430 48d1e8'),
        ('libp2p_on_partial_peers', 584, 208, 465, '4881ec48020000', '4889bc24d0000000 4889b424d8000000 4c89ff 488db424d0000000 488d9424e0000000', '488b8424e0000000 83e001'),
        ('libp2p_on_partial_peers', 584, 208, 959, '4881ec48020000', '4889bc24d0000000 4889b424d8000000 4c89ff 488db424d0000000 488d9424e0000000', '488b8424e0000000 488b4c2418 48894108'),
        ('libp2p_on_partial_send', 360, 32, 339, '4881ec68010000', '48897c2420 4889742428 4c89ff 488d742420 488d542430', '488b442430 83e001'),
    ),
    'riscv64': (
        ('libp2p_rpc_partial', 736, 224, 394, 'd2010113', 'f1aa f5ae 8566 118c 1990', '754e e92a'),
        ('libp2p_wants_partial', 144, 112, 40, '7175', 'f8aa fcae 8566 188c 0110', '650a 892a'),
        ('libp2p_sends_partial', 144, 112, 40, '7175', 'f8aa fcae 8566 188c 0110', '650a 00155913'),
        ('libp2p_on_partial_peers', 656, 288, 332, 'd7010113', 'f22a f62e 8566 120c 1a10', '7552 8905'),
        ('libp2p_on_partial_peers', 656, 288, 524, 'd7010113', 'f22a f62e 8566 120c 1a10', '7552 00ac3423'),
        ('libp2p_on_partial_send', 432, 112, 238, '7161', 'f8aa fcae 8566 188c 0110', '650a 00157993'),
    ),
}


SENDS_PARTIAL = "libp2p_sends_partial"
SENDS_PARTIAL_EDGE = {
    "x86_64": (40, 24, 23, "4883ec28",
        "4883ec28 48893c24 4889742408 4889542410 488d542418",
        "488b3c24 488b742408 4883c608 488d542420", 68, "488b4c2418 48d1e9 4821c8"),
    "arm64": (64, 40, 20, "a9bc7bfd",
        "a9bc7bfd 910003fd a90107e0 f90013e2 9100a3e2",
        "a94107e0 91002021 9100c3e2", 44, "a94297e4 8b050063 f9400463 d3420863 8a440463"),
    "riscv64": (48, 32, 12, "7179",
        "7179 e006 e42a e82e ec32 1010",
        "6522 65c2 05a1 1030", 42, "7302 00135313 0062f2b3"),
}
PEERS_LATER_EDGE = {"x86_64": (959, 1002), "arm64": (728, 752), "riscv64": (524, 536)}


WANTS_PARTIAL = "libp2p_wants_partial"
WANTS_READ = {
    "x86_64": (68, "488b4c2418 83e101 4821c8"),
    "arm64": (44, "a94297e4 8b050063 f9400463 d3430c63 8a040063"),
    "riscv64": (42, "7302 00137313 0062f2b3"),
}
WANTS_PEERS_EDGE = {"arm64": 1036, "x86_64": 1318, "riscv64": 752}

def caller_edge(runner, target, isa, leaf, length, nm, listing):
    indices = {address: index for index, (address, _, _) in enumerate(listing)}
    expected = {}
    sends = linked_address(runner, target, 1, nm, SENDS_PARTIAL)
    frame_size, output, site, marker, prefix, suffix, read_offset, read_encoding = SENDS_PARTIAL_EDGE[isa]
    moved = listing[indices[sends]][1] == marker
    wants = linked_address(runner, target, 1, nm, WANTS_PARTIAL)
    wants_moved = listing[indices[wants]][1] == marker
    for symbol, frame, slot, offset, prologue, setup, continuation in CALLS[isa]:
        caller = linked_address(runner, target, 1, nm, symbol)
        if (symbol == SENDS_PARTIAL and moved) or (symbol == WANTS_PARTIAL and wants_moved):
            read_site, read_bytes = WANTS_READ[isa] if symbol == WANTS_PARTIAL else (read_offset, read_encoding)
            start = indices[caller + read_site]
            reading = read_bytes.split()
            if [row[1] for row in listing[start:start + len(reading)]] != reading:
                raise ValueError(f"{runner}: changed {symbol} support-bit consumption")
            expected[caller + site] = (symbol, frame_size, None, output, site, prefix.split(), suffix.split())
            continue
        if symbol == "libp2p_on_partial_peers" and moved and offset == PEERS_LATER_EDGE[isa][0]:
            offset = WANTS_PEERS_EDGE[isa] if wants_moved else PEERS_LATER_EDGE[isa][1]
        entry = indices[caller] + (6 if isa == "x86_64" else 0)
        needed = 24
        if [r[1] for r in listing[entry:entry + len(prologue.split())]] != prologue.split() or slot % 8 != 0 or slot + needed > frame:
            raise ValueError(f"{runner}: changed local frame of {symbol}")
        expected[caller + offset] = (symbol, frame, slot, slot + 16, offset, setup.split(), continuation.split())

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
        symbol, frame, slot, output, offset, setup, continuation = expected.pop(address)
        before = [row[1] for row in listing[index - len(setup):index]]
        after = [row[1] for row in listing[index + 1:index + 1 + len(continuation)]]
        if before != setup or after != continuation:
            raise ValueError(f"{runner}: changed {symbol} arguments or result consumption")
        edges.append({"caller": symbol, "offset": offset, "frame": frame,
                      "query_offset": slot, "result_offset": output,
                      "setup": setup, "continuation": continuation})
    if expected:
        raise ValueError(f"{runner}: missing the original calls to {ENTRY}")
    return edges


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "partial-flags-test.o":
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
    entry = vector_address(runner, system, nm, "_test_partial_flags" if system == "macos" else "test_partial_flags")
    if text_bytes(runner, leaf, len(model), objdump) != model:
        raise ValueError(f"{runner}: vector executable has different {ENTRY} bytes")
    instructions = disassembly(runner, objdump, isa, f"--start-address={entry:#x}",
                               f"--stop-address={entry + 8:#x}")
    branch = BRANCH.match(instructions[0][2]) if instructions and instructions[0][0] == entry else None
    if not branch or branch[1] not in {"b", "j", "jmp", "jmpq"} or int(branch[2], 16) != leaf:
        raise ValueError(f"{runner}: direct test must tail-branch to {ENTRY}")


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
    if set(images) != set(CALLS):
        raise ValueError("expected three independently pinned images")
    image = bytes(images[isa])
    leaf = linked_address(runner, args.target, len(image), args.nm, ENTRY)
    if text_bytes(runner, leaf, len(image), args.objdump) != image:
        raise ValueError(f"{runner}: linked bytes disagree with {ENTRY}'s reviewed image")
    check_vector_entry(args.vectors_runner, system, isa, image, args.nm, args.objdump)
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
        "calls": caller_edge(runner, args.target, isa, leaf, len(image), args.nm, listing),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
