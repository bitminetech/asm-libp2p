#!/usr/bin/env python3
"""Bind SendsPartial and its two nested invocations to the production and direct-vector images."""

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
ENTRY = "libp2p_sends_partial"
SYMBOLS = {"body": ENTRY, "flags": "libp2p_partial_flags", "topic": "libp2p_topic_at"}
CALL = re.compile(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?:\s|$)")
EDGE = re.compile(r"^(?:callq?|bl|b|j[a-z.]*|cbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
NESTED = {
    "x86_64": {"flags": (23, 28, -240), "topic": (46, 51, -22992)},
    "arm64": {"flags": (20, 24, -240), "topic": (36, 40, -21920)},
    "riscv64": {"flags": (12, 16, -224), "topic": (24, 28, -16416)},
}
CALLERS = {
    "x86_64": {
        "libp2p_gs_idontwant": (160, 32, 72, "4883ec48",
            "488b7310 48897c2420 4889742428 4c89ff 488d742420 488d542430",
            "488b442430 4885c0"),
        "libp2p_on_partial_peers": (491, 208, 584, "4881ec48020000",
            "4c89e6 4889bc24d0000000 4889b424d8000000 4c89ff 488db424d0000000 488d9424e0000000",
            "488b8424e0000000 480b442418 4885c0"),
    },
    "arm64": {
        "libp2p_gs_idontwant": (188, 96, 128, "a9b87bfd",
            "f9400a61 f90033e0 f90037e1 aa1b03e0 910183e1 9101c3e2",
            "f9403be0"),
        "libp2p_on_partial_peers": (436, 272, 608, "a9ba7bfd",
            "aa1503e1 f9008be0 f9008fe1 aa1b03e0 910443e1 910483e2",
            "f94093e0 aa1a0000"),
    },
    "riscv64": {
        "libp2p_gs_idontwant": (138, 112, 144, "7175",
            "688c f8aa fcae 8566 188c 0110", "650a"),
        "libp2p_on_partial_peers": (336, 288, 656, "d7010113",
            "85ce f22a f62e 8566 120c 1a10", "7552 01856533"),
    },
}


WANTS_PARTIAL = "libp2p_wants_partial"
WANTS_PROLOGUE = {"x86_64": "4883ec28", "arm64": "a9bc7bfd", "riscv64": "7179"}
RELOCATED_NESTED = {
    "x86_64": {"flags": (23, 28, -208), "topic": (46, 51, -23040)},
    "arm64": {"flags": (20, 24, -192), "topic": (36, 40, -21936)},
    "riscv64": {"flags": (12, 16, -176), "topic": (24, 28, -16432)},
}
RELOCATED_PEERS = {"arm64": 436, "x86_64": 491, "riscv64": 336}


def check_callers(runner, target, isa, body, size, listing, nm):
    indices = {addr: idx for idx, (addr, _, _) in enumerate(listing)}
    expected = {}
    checked = []
    wants = linked_address(runner, target, 1, nm, WANTS_PARTIAL)
    wants_moved = listing[indices[wants]][1] == WANTS_PROLOGUE[isa]
    for name, (offset, slot, frame_size, frame, prefix, suffix) in CALLERS[isa].items():
        start = linked_address(runner, target, 1, nm, name)
        prologue = indices[start] + (6 if isa == "x86_64" else 0)
        if listing[prologue][1] != frame or slot % 8 or slot + 24 > frame_size:
            raise ValueError(f"{runner}: wrong frame for {name}")
        if name == "libp2p_on_partial_peers" and wants_moved:
            offset = RELOCATED_PEERS[isa]
        call = indices[start + offset]
        before, after = prefix.split(), suffix.split()
        if ([row[1] for row in listing[call-len(before):call]] != before or
                [row[1] for row in listing[call+1:call+1+len(after)]] != after):
            raise ValueError(f"{runner}: {name}+{offset:#x} differs at buffer setup or return")
        actual = CALL.match(listing[call][2])
        if not actual or int(actual[1], 16) != body:
            raise ValueError(f"{runner}: {name}+{offset:#x} does not call {ENTRY}")
        expected[start + offset] = name
        checked.append({"caller": name, "offset": offset, "frame": frame_size,
                        "query_slot": slot, "output_slot": slot + 16})
    for addr, _, instruction in listing:
        transfer = EDGE.match(instruction)
        if body <= addr < body + size or not transfer:
            continue
        if body <= int(transfer[1], 16) < body + size and expected.pop(addr, None) is None:
            raise ValueError(f"{runner}: unexpected edge into {ENTRY} at {addr:#x}")
    if expected:
        raise ValueError(f"{runner}: missing {ENTRY} callers {expected}")
    return checked


def vector_address(path, platform, nm, name):
    if platform == "macos":
        path_map = path.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", path_map, re.M))
        records = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                             + re.escape(name) + r"$", path_map, re.M)
        addresses = [addr for addr, owner in records
                     if Path(objects.get(owner, "")).name == "sends-partial-test.o"]
    else:
        symbols = subprocess.check_output([nm, "--defined-only", str(path)], text=True)
        addresses = re.findall(r"^([0-9a-fA-F]+)\s+[tT]\s+" + re.escape(name) + r"$",
                               symbols, re.M)
    if len(addresses) != 1:
        raise ValueError(f"{path}: expected one vector image definition of {name}")
    return int(addresses[0], 16)


def check_nested(path, isa, addresses, image, objdump, nested):
    body = addresses["body"]
    for name, address in addresses.items():
        expected = bytes(image[name])
        if text_bytes(path, address, len(expected), objdump) != expected:
            raise ValueError(f"{path}: {SYMBOLS[name]} image mismatch at {address:#x}")
    end = body + len(image["body"])
    rows = disassembly(path, objdump, isa, f"--start-address={body:#x}", f"--stop-address={end:#x}")
    rows = [(address, encoding, op) for address, encoding, op in rows if body <= address < end]
    sites = {address: len(encoding) // 2 for address, encoding, _ in rows}
    actual = [(address - body, int(match[1], 16)) for address, _, op in rows
              if (match := CALL.match(op))]
    expected = []
    links = {}
    for callee, (offset, resume, delta) in nested.items():
        address = addresses[callee]
        if address != body + delta or sites.get(body + offset, 0) != resume - offset or body + resume not in sites:
            raise ValueError(f"{path}: wrong call or continuation of {SYMBOLS[callee]}")
        expected.append((offset, address))
        links[callee] = {"offset": offset, "resume": resume, "delta": delta}
    if actual != expected:
        raise ValueError(f"{path}: changed nested calls in {ENTRY}")
    return links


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
    runner_name = "runner.exe" if system == "windows" else "runner"
    runner = args.runner or ROOT / "build" / args.target / runner_name
    models = json.loads(args.model.read_text())
    if set(models) != set(NESTED) or set(models[isa]) != set(SYMBOLS):
        raise ValueError("expected wrapper and both callee images for all three ISAs")
    image = models[isa]
    addresses = {name: linked_address(runner, args.target, len(image[name]), args.nm, symbol)
                 for name, symbol in SYMBOLS.items()}
    listing = disassembly(runner, args.objdump, isa)
    wants = linked_address(runner, args.target, 1, args.nm, WANTS_PARTIAL)
    allocation = next(code for address, code, _ in listing if address == wants)
    nested = (RELOCATED_NESTED if allocation == WANTS_PROLOGUE[isa] else NESTED)[isa]
    links = check_nested(runner, isa, addresses, image, args.objdump, nested)
    callers = check_callers(runner, args.target, isa, addresses["body"], len(image["body"]), listing, args.nm)
    peer_checker = runpy.run_path(str(ROOT / "tests/verify/peer_at_linked_image.py"))
    topic_checker = runpy.run_path(str(ROOT / "tests/verify/topic_at_linked_image.py"))
    flags_checker = runpy.run_path(str(ROOT / "verification/partial-flags/check-linked.py"))
    peer = linked_address(runner, args.target, 1, args.nm, peer_checker["LEAF"])
    prior_calls = {
        "peer_at": peer_checker["check_callers"](runner, args.target, isa, peer, args.nm, listing),
        "topic_at": topic_checker["check_callers"](
            runner, args.target, isa, addresses["topic"], args.nm, listing),
        "partial_flags": flags_checker["caller_edge"](
            runner, args.target, isa, addresses["flags"], len(image["flags"]), args.nm, listing),
    }
    vector = args.vectors_runner
    vector_addresses = {name: vector_address(vector, system, args.nm, symbol)
                        for name, symbol in SYMBOLS.items()}
    check_nested(vector, isa, vector_addresses, image, args.objdump, nested)
    entry_name = "_test_sends_partial" if system == "macos" else "test_sends_partial"
    entry = vector_address(vector, system, args.nm, entry_name)
    rows = disassembly(vector, args.objdump, isa, f"--start-address={entry:#x}",
                       f"--stop-address={entry + 8:#x}")
    jump = re.match(r"^(?:b|j|jmpq?) (0x[0-9a-f]+)(?:\s|$)", rows[0][2]) if rows and rows[0][0] == entry else None
    if not jump or int(jump[1], 16) != vector_addresses["body"]:
        raise ValueError(f"{vector}: direct vector entry does not reach {ENTRY}")
    print(json.dumps({
        "target": args.target, "address": addresses["body"], "entry": ENTRY, "nested": links, "callers": callers,
        "prior_callers": prior_calls,
        "image_sha256": {name: hashlib.sha256(bytes(code)).hexdigest() for name, code in image.items()},
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "vectors_sha256": hashlib.sha256(vector.read_bytes()).hexdigest(),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
