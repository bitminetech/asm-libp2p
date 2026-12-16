#!/usr/bin/env python3
"""Check the linked inbound update, its caller and both record lookups."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess

shared = runpy.run_path(str(Path(__file__).with_name("wake_at_linked_image.py")))
ROOT, TARGETS = shared["ROOT"], shared["TARGETS"]
linked_address = shared["linked_address"]
text_bytes = shared["text_bytes"]
disassembly = shared["disassembly"]
ENTRY = "libp2p_gossip_in_ready"
CALLEES = ("libp2p_stream_index", "libp2p_peer_at")
OWNERS = ("libp2p_stream_ms",)
CALLER_PINS = {
    "arm64": ((0x2f0, "a9ae7bfd", 288, 96, "cb1b0269 f90033e9 aa1b03e0 910183e1", "14000080"),),
    "x86_64": ((0x3c4, "4881ece8000000", 232, 32, "4889d8 4c29f8 4889442420 4c89ff 488d742420", "e94b020000"),),
    "riscv64": ((0x296, "7169", 304, 112, "419482b3 f896 8566 188c", "aa41"),),
}
NESTED_PIN = {
    "arm64": ((16, 4, -23760), (48, 4, -9808)),
    "x86_64": ((18, 5, -24208), (55, 5, -9776)),
    "riscv64": ((10, 4, -19104), (34, 4, -7616)),
}
PRIOR = ("stream_index", "peer_at")
DIRECT_CALL = re.compile(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?: |$)")


def target_of(row):
    branch = DIRECT_CALL.match(row[2])
    return int(branch[1], 16) if branch else None


def vector_address(path, platform, nm, name):
    if platform == "macos":
        path_map = path.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", path_map, re.M))
        records = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                             + re.escape(name) + r"$", path_map, re.M)
        addresses = [addr for addr, owner in records
                     if Path(objects.get(owner, "")).name == "gossip-in-ready-test.o"]
    else:
        symbols = subprocess.check_output([nm, "--defined-only", str(path)], text=True)
        addresses = re.findall(r"^([0-9a-fA-F]+)\s+[tT]\s+" + re.escape(name) + r"$",
                               symbols, re.M)
    if len(addresses) != 1:
        raise ValueError(f"{path}: expected one vector definition of {name}")
    return int(addresses[0], 16)


def check_image(path, isa, entry, targets, body, callees, listing, objdump):
    for name, address, expected in zip((ENTRY, *CALLEES), (entry, *targets), (body, *callees), strict=True):
        if text_bytes(path, address, len(expected), objdump) != expected:
            raise ValueError(f"{path}: {name} instruction image differs")
    addresses = {row[0] for row in listing}
    calls = [(row[0] - entry, len(row[1]) // 2, target_of(row)) for row in listing
             if entry <= row[0] < entry + len(body) and target_of(row) is not None]
    expected = [(offset, width, entry + delta) for offset, width, delta in NESTED_PIN[isa]]
    if calls != expected or [addr for _, _, addr in calls] != targets:
        raise ValueError(f"{path}: incorrect {ENTRY} call targets")
    resumes = [entry + offset + width for offset, width, _ in calls]
    if any(resume not in addresses for resume in resumes):
        raise ValueError(f"{path}: missing {ENTRY} continuation")
    return resumes


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--runner", type=Path)
    parser.add_argument("--vectors-runner", type=Path, required=True)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    options = parser.parse_args()
    system, isa = options.target.split("-", 1)
    runner = options.runner or ROOT / "build" / options.target / (
        "runner.exe" if system == "windows" else "runner")
    reference = json.loads(options.model.read_text())
    if set(reference) != set(NESTED_PIN):
        raise ValueError("expected the three checked inbound instruction images")
    image = bytes(reference[isa]["body"])
    callees = [bytes(reference[isa][part]) for part in ("stream", "peer")]
    entry = linked_address(runner, options.target, len(image), options.nm, ENTRY)
    targets = [linked_address(runner, options.target, len(code), options.nm, name)
               for name, code in zip(CALLEES, callees, strict=True)]
    listing = disassembly(runner, options.objdump, isa)
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    resume = check_image(runner, isa, entry, targets, image, callees, listing, options.objdump)
    calls = []
    for owner, pins in zip(OWNERS, CALLER_PINS[isa], strict=True):
        offset, allocation, extent, slot, setup, continuation = pins
        start = linked_address(runner, options.target, 1, options.nm, owner)
        alloc_index = positions[start] + (6 if isa == "x86_64" else 0)
        if listing[alloc_index][1] != allocation or slot % 8 or slot + 16 > extent:
            raise ValueError(f"{runner}: incorrect {owner} stack allocation")
        index = positions[start + offset]
        setup, continuation = setup.split(), continuation.split()
        before = [row[1] for row in listing[index - len(setup):index]]
        after = [row[1] for row in listing[index + 1:index + 1 + len(continuation)]]
        if target_of(listing[index]) != entry or before != setup or after != continuation:
            raise ValueError(f"{runner}: incorrect {owner} inbound call boundary")
        calls.append({"caller": owner, "offset": offset, "frame": extent, "query_slot": slot,
                      "setup": before, "continuation": after})
    transfer = re.compile(r"^(?:callq?|bl|b|j[a-z.]*|cbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?: |$)")
    incoming = [addr for addr, _, op in listing
                if not entry <= addr < entry + len(image) and (edge := transfer.match(op))
                and entry <= int(edge[1], 16) < entry + len(image)]
    checked = [linked_address(runner, options.target, 1, options.nm, call["caller"]) + call["offset"]
               for call in calls]
    if sorted(incoming) != sorted(checked):
        raise ValueError(f"{runner}: unexpected incoming edge to inbound")
    prior = {}
    for name in PRIOR:
        checker = runpy.run_path(str(Path(__file__).with_name(f"{name}_linked_image.py")))
        address = linked_address(runner, options.target, 1, options.nm, checker["LEAF"])
        prior[name] = checker["check_callers"](runner, options.target, isa, address, options.nm, listing)

    vector = options.vectors_runner
    vector_body = vector_address(vector, system, options.nm, ENTRY)
    vector_targets = [vector_address(vector, system, options.nm, name) for name in CALLEES]
    adapter = "_test_gossip_in_ready" if system == "macos" else "test_gossip_in_ready"
    vector_entry = vector_address(vector, system, options.nm, adapter)
    vector_listing = disassembly(vector, options.objdump, isa)
    check_image(vector, isa, vector_body, vector_targets, image, callees, vector_listing, options.objdump)
    jump = next((re.match(r"^(?:b|j|jmpq?) (0x[0-9a-f]+)(?: |$)", op)
                 for addr, _, op in vector_listing if addr == vector_entry), None)
    if not jump or int(jump[1], 16) != vector_body:
        raise ValueError(f"{vector}: vector entry does not jump to {ENTRY}")
    print(json.dumps({"target": options.target, "entry": ENTRY, "address": entry,
                      "image_sha256": hashlib.sha256(image).hexdigest(),
                      "callee_sha256": [hashlib.sha256(c).hexdigest() for c in callees],
                      "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
                      "vectors_sha256": hashlib.sha256(vector.read_bytes()).hexdigest(),
                      "targets": targets, "resume": resume,
                      "callers": calls, "prior_callers": prior}, sort_keys=True))



if __name__ == "__main__":
    main()
