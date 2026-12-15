#!/usr/bin/env python3
"""Check the linked fanout update, its two callers, and its PeerTopicAt target."""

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
ENTRY = "libp2p_fanout_clear_topic"
CALLEE = "libp2p_pt"
OWNERS = ("libp2p_subscribe", "libp2p_fanout_maintain")
CALLER_PINS = {
    "arm64": (
        (496, "a9ba7bfd", 608, 96, "cb1b0269 a90627f4 aa1b03e0 910183e1", "f9417769 eb0902bf"),
        (112, "a9b67bfd", 160, 96, "cb1b0289 a90627f3 aa1b03e0 910183e1", "aa1403e0"),
    ),
    "x86_64": (
        (497, "4881ec48020000", 584, 48, "4889d8 4c29f8 48896c2430 4889442438 4c89ff 488d742430", "4d3ba7e8020000"),
        (104, "4883ec68", 104, 32, "4c89ff 488d742420", "4889ef"),
    ),
    "riscv64": (
        (394, "d7010113", 656, 128, "419482b3 e14a e516 8566 010c", "2e8cb283"),
        (84, "7171", 176, 112, "419902b3 f8a6 fc96 8566 188c", "854a"),
    ),
}
NESTED_PIN = {"arm64": (60, 4, -18240), "x86_64": (55, 5, -19072), "riscv64": (44, 4, -13696)}
PRIOR = ("pt", "peer_at", "topic_tidy", "gs_ready", "topic_at", "topic_idx")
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
                     if Path(objects.get(owner, "")).name == "fanout-clear-topic-test.o"]
    else:
        symbols = subprocess.check_output([nm, "--defined-only", str(path)], text=True)
        addresses = re.findall(r"^([0-9a-fA-F]+)\s+[tT]\s+" + re.escape(name) + r"$",
                               symbols, re.M)
    if len(addresses) != 1:
        raise ValueError(f"{path}: expected one vector definition of {name}")
    return int(addresses[0], 16)


def check_image(path, isa, entry, peer_topic, body, callee, listing, objdump):
    for name, address, expected in ((ENTRY, entry, body), (CALLEE, peer_topic, callee)):
        if text_bytes(path, address, len(expected), objdump) != expected:
            raise ValueError(f"{path}: {name} instruction image differs")
    nested, width, delta = NESTED_PIN[isa]
    addresses = {row[0] for row in listing}
    calls = [(row[0] - entry, len(row[1]) // 2, target_of(row)) for row in listing
             if entry <= row[0] < entry + len(body) and target_of(row) is not None]
    if (peer_topic != entry + delta or calls != [(nested, width, peer_topic)]
            or entry + nested + width not in addresses):
        raise ValueError(f"{path}: incorrect {ENTRY} call or continuation to {CALLEE}")
    return entry + nested + width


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
        raise ValueError("expected the three checked fanout-clear instruction images")
    image, callee = (bytes(reference[isa][part]) for part in ("body", "peer_topic"))
    entry = linked_address(runner, options.target, len(image), options.nm, ENTRY)
    peer_topic = linked_address(runner, options.target, len(callee), options.nm, CALLEE)
    listing = disassembly(runner, options.objdump, isa)
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    resume = check_image(runner, isa, entry, peer_topic, image, callee, listing, options.objdump)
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
            raise ValueError(f"{runner}: incorrect {owner} fanout-clear call boundary")
        calls.append({"caller": owner, "offset": offset, "frame": extent, "query_slot": slot,
                      "setup": before, "continuation": after})
    transfer = re.compile(r"^(?:callq?|bl|b|j[a-z.]*|cbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?: |$)")
    incoming = [addr for addr, _, op in listing
                if not entry <= addr < entry + len(image) and (edge := transfer.match(op))
                and entry <= int(edge[1], 16) < entry + len(image)]
    checked = [linked_address(runner, options.target, 1, options.nm, call["caller"]) + call["offset"]
               for call in calls]
    if sorted(incoming) != sorted(checked):
        raise ValueError(f"{runner}: unexpected incoming edge to fanout-clear")
    prior = {}
    for name in PRIOR:
        checker = runpy.run_path(str(Path(__file__).with_name(f"{name}_linked_image.py")))
        address = linked_address(runner, options.target, 1, options.nm, checker["LEAF"])
        prior[name] = checker["check_callers"](runner, options.target, isa, address, options.nm, listing)

    vector = options.vectors_runner
    vector_body = vector_address(vector, system, options.nm, ENTRY)
    vector_callee = vector_address(vector, system, options.nm, CALLEE)
    adapter = "_test_fanout_clear_topic" if system == "macos" else "test_fanout_clear_topic"
    vector_entry = vector_address(vector, system, options.nm, adapter)
    vector_listing = disassembly(vector, options.objdump, isa)
    check_image(vector, isa, vector_body, vector_callee, image, callee, vector_listing, options.objdump)
    jump = next((re.match(r"^(?:b|j|jmpq?) (0x[0-9a-f]+)(?: |$)", op)
                 for addr, _, op in vector_listing if addr == vector_entry), None)
    if not jump or int(jump[1], 16) != vector_body:
        raise ValueError(f"{vector}: vector entry does not jump to {ENTRY}")
    print(json.dumps({"target": options.target, "entry": ENTRY, "address": entry,
                      "image_sha256": hashlib.sha256(image).hexdigest(),
                      "callee_sha256": hashlib.sha256(callee).hexdigest(),
                      "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
                      "vectors_sha256": hashlib.sha256(vector.read_bytes()).hexdigest(),
                      "peer_topic": peer_topic, "resume": resume,
                      "callers": calls, "prior_callers": prior}, sort_keys=True))



if __name__ == "__main__":
    main()
