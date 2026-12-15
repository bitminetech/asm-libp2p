#!/usr/bin/env python3
"""Check the heap allocator and its seven incoming adapters."""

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
ENTRY = "libp2p_heap_alloc"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 61, "x86_64": 62, "riscv64": 55}
CALLERS = {
    "arm64": (
        ("libp2p_conn_new", "a9b87bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            ((112,), "f90033e0 aa1b03e0 910183e1 9101a3e2 libp2p_heap_alloc f94037e0"),
        )),
        ("libp2p_stream_queue", "a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            ((52,), "f90033e0 aa1b03e0 910183e1 9101a3e2 libp2p_heap_alloc f94037e0"),
        )),
        ("libp2p_on_open_stream", "a9af7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            ((128,), "f90033e0 aa1b03e0 910183e1 9101a3e2 libp2p_heap_alloc f94037e0"),
        )),
        ("libp2p_gs_alloc", "a9b97bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            ((36,), "f90033e0 aa1b03e0 910183e1 9101a3e2 libp2p_heap_alloc f94037e0"),
        )),
        ("libp2p_gossip_rx", "a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            ((148,), "f90033e0 aa1b03e0 910183e1 9101a3e2 libp2p_heap_alloc f94037e0"),
        )),
        ("libp2p_rpc_msg", "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10a03ff", (
            ((420,), "f90033e0 aa1b03e0 910183e1 9101a3e2 libp2p_heap_alloc f94037e0"),
        )),
        ("libp2p_on_publish", "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10983ff", (
            ((376,), "f90033e0 aa1b03e0 910183e1 9101a3e2 libp2p_heap_alloc f94037e0"),
        )),
    ),
    "x86_64": (
        ("libp2p_conn_new", "53 55 4154 4155 4156 4157 4883ec48", (
            ((107,), "48897c2420 4c89ff 488d742420 488d542428 libp2p_heap_alloc 488b442428"),
        )),
        ("libp2p_stream_queue", "53 55 4154 4155 4156 4157 4881ecc8000000", (
            ((45,), "48897c2420 4c89ff 488d742420 488d542428 libp2p_heap_alloc 488b442428"),
        )),
        ("libp2p_on_open_stream", "53 55 4154 4155 4156 4157 4881ecd8000000", (
            ((135,), "48897c2420 4c89ff 488d742420 488d542428 libp2p_heap_alloc 488b442428"),
        )),
        ("libp2p_gs_alloc", "53 55 4154 4155 4156 4157 4883ec38", (
            ((21,), "48897c2420 4c89ff 488d742420 488d542428 libp2p_heap_alloc 488b442428"),
        )),
        ("libp2p_gossip_rx", "53 55 4154 4155 4156 4157 4881ecc8000000", (
            ((198,), "48897c2420 4c89ff 488d742420 488d542428 libp2p_heap_alloc 488b442428"),
        )),
        ("libp2p_rpc_msg", "53 55 4154 4155 4156 4157 4881ec48020000", (
            ((467,), "48897c2420 4c89ff 488d742420 488d542428 libp2p_heap_alloc 488b442428"),
        )),
        ("libp2p_on_publish", "53 55 4154 4155 4156 4157 4881ec48020000", (
            ((381,), "48897c2420 4c89ff 488d742420 488d542428 libp2p_heap_alloc 488b442428"),
        )),
    ),
    "riscv64": (
        ("libp2p_conn_new", "7175 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            ((80,), "f8aa 8566 188c 18b0 libp2p_heap_alloc 7566"),
        )),
        ("libp2p_stream_queue", "716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            ((44,), "f8aa 8566 188c 18b0 libp2p_heap_alloc 7566"),
        )),
        ("libp2p_on_open_stream", "712d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            ((100,), "f8aa 8566 188c 18b0 libp2p_heap_alloc 7566"),
        )),
        ("libp2p_gs_alloc", "7119 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            ((32,), "f8aa 8566 188c 18b0 libp2p_heap_alloc 7566"),
        )),
        ("libp2p_gossip_rx", "716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            ((138,), "f8aa 8566 188c 18b0 libp2p_heap_alloc 7566"),
        )),
        ("libp2p_rpc_msg", "d7010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            ((310,), "f8aa 8566 188c 18b0 libp2p_heap_alloc 7566"),
        )),
        ("libp2p_on_publish", "d7010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            ((284,), "f8aa 8566 188c 18b0 libp2p_heap_alloc 7566"),
        )),
    ),
}


def caller_edge(runner, target, isa, leaf, length, nm, listing, objdump):
    locations = {addr: j for j, (addr, _, _) in enumerate(listing)}
    expected = set()
    evidence = []
    for name, prologue, groups in CALLERS[isa]:
        start = linked_address(runner, target, 1, nm, name)
        first = locations[start]
        if [row[1] for row in listing[first:first+len(prologue.split())]] != prologue.split():
            raise ValueError(f"{runner}: changed caller frame in {name}")
        for offsets, pattern in groups:
            for offset in offsets:
                cursor = start + offset
                index = locations[cursor]
                for j, pin in enumerate(pattern.split()):
                    addr, raw, decoded = listing[index+j]
                    if addr != cursor:
                        raise ValueError(f"{runner}: instruction gap in {name}")
                    enc = bytes.fromhex(raw)
                    cursor += len(enc)
                    if pin != ENTRY:
                        if raw != pin:
                            raise ValueError(f"{runner}: changed adapter in {name}+{addr-start}")
                        continue
                    branch = BRANCH.match(decoded)
                    if not branch or branch[1] not in CALL_OPS or int(branch[2], 16) != leaf or call_target(
                            isa, addr, enc if isa == "x86_64" else enc[::-1]) != leaf:
                        raise ValueError(f"{runner}: mismatched call in {name}")
                    expected.add(addr)
                    evidence.append(dict(caller=name, offset=addr-start, resume=cursor-start))
    if len(expected) != 7:
        raise ValueError(f"{runner}: missing or overlapping heap-alloc adapters")
    for addr, _, op in listing:
        branch = BRANCH.match(op)
        if branch and not leaf <= addr < leaf+length and leaf <= int(branch[2], 16) < leaf+length:
            if addr not in expected:
                raise ValueError(f"{runner}: unexpected incoming branch at {addr:#x}")
            expected.remove(addr)
    if expected:
        raise ValueError(f"{runner}: missing heap-alloc call")
    return evidence


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "heap-alloc-test.o":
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
    entry = vector_address(runner, system, nm, "_test_heap_alloc" if system == "macos" else "test_heap_alloc")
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
    if set(images) != set(LENGTHS):
        raise ValueError("expected a heap-alloc image for each ISA")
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
        "calls": caller_edge(runner, args.target, isa, leaf, len(image), args.nm, listing, args.objdump),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
