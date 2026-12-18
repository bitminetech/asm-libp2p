#!/usr/bin/env python3
"""Bind WantsPartial and its two nested invocations to the production and direct-vector images."""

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
ENTRY = "libp2p_wants_partial"
SYMBOLS = {"body": ENTRY, "flags": "libp2p_partial_flags", "topic": "libp2p_topic_at"}
CALL = re.compile(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?:\s|$)")
EDGE = re.compile(r"^(?:callq?|bl|b|j[a-z.]*|cbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
NESTED = {
    "x86_64": {"flags": (23, 28, -96), "topic": (46, 51, -22928)},
    "arm64": {"flags": (20, 24, -96), "topic": (36, 40, -21840)},
    "riscv64": {"flags": (12, 16, -96), "topic": (24, 28, -16352)},
}
CALLERS = {
    "arm64": {
        "libp2p_on_publish": (1356, 96, 608, "a9ba7bfd",
            "aa1503e1 f90033e0 f90037e1 aa1b03e0 910183e1 9101c3e2", "f9403be0"),
        "libp2p_on_validation": (724, 96, 256, "a9b07bfd",
            "f9400a81 f90033e0 f90037e1 aa1b03e0 910183e1 9101c3e2", "f9403be0"),
        "libp2p_on_partial_peers": (476, 272, 608, "a9ba7bfd",
            "aa1503e1 f9008be0 f9008fe1 aa1b03e0 910443e1 910483e2", "f94093e0 aa0003fa"),
        "libp2p_emit_gossip": (580, 128, 352, "a9aa7bfd",
            "aa1303e1 f90043e0 f90047e1 aa1b03e0 910203e1 910243e2", "f9404be0"),
    },
    "x86_64": {
        "libp2p_on_publish": (1591, 32, 584, "4881ec48020000",
            "4c89e6 48897c2420 4889742428 4c89ff 488d742420 488d542430", "488b442430 4885c0"),
        "libp2p_on_validation": (894, 32, 200, "4881ecc8000000",
            "488b7510 48897c2420 4889742428 4c89ff 488d742420 488d542430", "488b442430 4885c0"),
        "libp2p_on_partial_peers": (526, 208, 584, "4881ec48020000",
            "4c89e6 4889bc24d0000000 4889b424d8000000 4c89ff 488db424d0000000 488d9424e0000000", "488b8424e0000000 4889442418"),
        "libp2p_emit_gossip": (747, 64, 296, "4881ec28010000",
            "4889de 48897c2440 4889742448 4c89ff 488d742440 488d542450", "488b442450 4885c0"),
    },
    "riscv64": {
        "libp2p_on_publish": (920, 112, 656, "d7010113",
            "85ce f8aa fcae 8566 188c 0110", "650a"),
        "libp2p_on_validation": (526, 112, 272, "716d",
            "01093583 f8aa fcae 8566 188c 0110", "650a"),
        "libp2p_on_partial_peers": (364, 288, 656, "d7010113",
            "85ce f22a f62e 8566 120c 1a10", "7552 8c2a"),
        "libp2p_emit_gossip": (446, 144, 368, "7149",
            "85a6 e92a ed2e 8566 090c 1110", "750a"),
    },
}


def check_callers(runner, target, isa, body, size, listing, nm):
    indices = {addr: idx for idx, (addr, _, _) in enumerate(listing)}
    expected = {}
    checked = []
    for name, (offset, slot, frame_size, frame, prefix, suffix) in CALLERS[isa].items():
        start = linked_address(runner, target, 1, nm, name)
        prologue = indices[start] + (6 if isa == "x86_64" else 0)
        if listing[prologue][1] != frame or slot % 8 or slot + 24 > frame_size:
            raise ValueError(f"{runner}: wrong frame for {name}")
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
                     if Path(objects.get(owner, "")).name == "wants-partial-test.o"]
    else:
        symbols = subprocess.check_output([nm, "--defined-only", str(path)], text=True)
        addresses = re.findall(r"^([0-9a-fA-F]+)\s+[tT]\s+" + re.escape(name) + r"$",
                               symbols, re.M)
    if len(addresses) != 1:
        raise ValueError(f"{path}: expected one vector image definition of {name}")
    return int(addresses[0], 16)


def check_nested(path, isa, addresses, image, objdump):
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
    for callee, (offset, resume, delta) in NESTED[isa].items():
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
    parser.add_argument("--sends-vectors-runner", type=Path, required=True)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    system, isa = args.target.split("-", 1)
    runner_name = "runner.exe" if system == "windows" else "runner"
    runner = args.runner or ROOT / "build" / args.target / runner_name
    models = json.loads(args.model.read_text())
    if set(models) != {"wants_partial", "sends_partial"}:
        raise ValueError("expected both fully checked predicate models")
    sends_checker = runpy.run_path(str(ROOT / "verification/sends-partial/check-linked.py"))
    sends_image = models["sends_partial"][isa]
    sends_addresses = {name: linked_address(runner, args.target, len(sends_image[name]), args.nm, symbol)
                       for name, symbol in sends_checker["SYMBOLS"].items()}
    sends_nested = sends_checker["RELOCATED_NESTED"][isa]
    sends_links = sends_checker["check_nested"](runner, isa, sends_addresses, sends_image, args.objdump, sends_nested)
    sends_vector_addresses = {
        name: sends_checker["vector_address"](args.sends_vectors_runner, system, args.nm, symbol)
        for name, symbol in sends_checker["SYMBOLS"].items()
    }
    sends_checker["check_nested"](args.sends_vectors_runner, isa, sends_vector_addresses,
                                 sends_image, args.objdump, sends_nested)
    models = models["wants_partial"]
    if set(models) != set(NESTED) or set(models[isa]) != {*SYMBOLS, "seen"}:
        raise ValueError("expected wrapper and both callee images for all three ISAs")
    image = {name: models[isa][name] for name in SYMBOLS}
    addresses = {name: linked_address(runner, args.target, len(image[name]), args.nm, symbol)
                 for name, symbol in SYMBOLS.items()}
    links = check_nested(runner, isa, addresses, image, args.objdump)
    listing = disassembly(runner, args.objdump, isa)
    callers = check_callers(runner, args.target, isa, addresses["body"], len(image["body"]), listing, args.nm)
    peer_checker = runpy.run_path(str(ROOT / "tests/verify/peer_at_linked_image.py"))
    topic_checker = runpy.run_path(str(ROOT / "tests/verify/topic_at_linked_image.py"))
    flags_checker = runpy.run_path(str(ROOT / "verification/partial-flags/check-linked.py"))
    peer = linked_address(runner, args.target, 1, args.nm, peer_checker["LEAF"])
    seen_checker = runpy.run_path(str(ROOT / "verification/seen-delivered/check-linked.py"))
    seen_image = bytes(models[isa]["seen"])
    seen = linked_address(runner, args.target, len(seen_image), args.nm, seen_checker["ENTRY"])
    if text_bytes(runner, seen, len(seen_image), args.objdump) != seen_image:
        raise ValueError(f"{runner}: changed SeenDelivered bytes")
    prior_calls = {
        "sends_partial": sends_checker["check_callers"](
            runner, args.target, isa, sends_addresses["body"], len(sends_image["body"]), listing, args.nm),
        "seen_delivered": seen_checker["caller_edge"](
            runner, args.target, isa, seen, len(seen_image), args.nm, listing),
        "peer_at": peer_checker["check_callers"](runner, args.target, isa, peer, args.nm, listing),
        "topic_at": topic_checker["check_callers"](
            runner, args.target, isa, addresses["topic"], args.nm, listing),
        "partial_flags": flags_checker["caller_edge"](
            runner, args.target, isa, addresses["flags"], len(image["flags"]), args.nm, listing),
    }
    vector = args.vectors_runner
    vector_addresses = {name: vector_address(vector, system, args.nm, symbol)
                        for name, symbol in SYMBOLS.items()}
    check_nested(vector, isa, vector_addresses, image, args.objdump)
    entry_name = "_test_wants_partial" if system == "macos" else "test_wants_partial"
    entry = vector_address(vector, system, args.nm, entry_name)
    rows = disassembly(vector, args.objdump, isa, f"--start-address={entry:#x}",
                       f"--stop-address={entry + 8:#x}")
    jump = re.match(r"^(?:b|j|jmpq?) (0x[0-9a-f]+)(?:\s|$)", rows[0][2]) if rows and rows[0][0] == entry else None
    if not jump or int(jump[1], 16) != vector_addresses["body"]:
        raise ValueError(f"{vector}: direct vector entry does not reach {ENTRY}")
    print(json.dumps({
        "target": args.target, "address": addresses["body"], "entry": ENTRY, "nested": links, "callers": callers,
        "prior_callers": prior_calls, "sends_partial_nested": sends_links,
        "sends_vectors_sha256": hashlib.sha256(args.sends_vectors_runner.read_bytes()).hexdigest(),
        "image_sha256": {name: hashlib.sha256(bytes(code)).hexdigest() for name, code in image.items()},
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "vectors_sha256": hashlib.sha256(vector.read_bytes()).hexdigest(),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
