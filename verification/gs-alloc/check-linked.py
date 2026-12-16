#!/usr/bin/env python3
"""Check the send-chunk allocator and its three incoming adapters."""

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
ENTRY = "libp2p_gs_alloc"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 67, "x86_64": 67, "riscv64": 60}
CALLERS = {
    "arm64": (
        ("libp2p_stream_queue", "a9bd7bfd 910003fd f9400423 b40003c3", (
            ((16,), "a90107e0 f90013e2 libp2p_gs_alloc a94107e0 f94013e2 f9400023 b4000323 f9400824"),
        )),
        ("libp2p_gs_rpc", "a9b27bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            ((132,), "f90037e0 aa1b03e0 910183e1 libp2p_gs_alloc f94033e1 b4000541 8b010360 91006000 aa0103f8"),
        )),
        ("libp2p_identify", "a9b27bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10143ff", (
            ((452,), "f9005fe0 aa1b03e0 9102c3e1 libp2p_gs_alloc f9405be1 b40018e1 8b010360 91006000 aa0103f8"),
        )),
    ),
    "x86_64": (
        ("libp2p_stream_queue", "4883ec38 488b4608 4885c0 7476", (
            ((13,), "48897c2420 4889742428 4889542430 libp2p_gs_alloc 488b7c2420 488b742428 488b542430 4c8b06 4d85c0 7452"),
        )),
        ("libp2p_gs_rpc", "53 55 4154 4155 4156 4157 4881eca8000000", (
            ((156,), "48897c2428 4c89ff 488d742420 libp2p_gs_alloc 488b542420 4885d2 0f84a1000000 498d441718 4889542408"),
        )),
        ("libp2p_identify", "53 55 4154 4155 4156 4157 4881ecd8000000", (
            ((637,), "48897c2478 4c89ff 488d742470 libp2p_gs_alloc 488b542470 4885d2 0f84cd040000 498d441718 4889542408"),
        )),
    ),
    "riscv64": (
        ("libp2p_stream_queue", "fe010113 00113c23 0085b283 08028063", (
            ((16,), "00a13023 00b13423 00c13823 libp2p_gs_alloc 00013503 00813583 01013603 0005b683 06068263"),
        )),
        ("libp2p_gs_rpc", "7151 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            ((90,), "fcaa 8566 188c libp2p_gs_alloc 75c6 c9b5 00bc8533 0561 8b2e"),
        )),
        ("libp2p_identify", "7129 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            ((318,), "e5aa 8566 018c libp2p_gs_alloc 658e 24058163 00bc8533 0561 8b2e"),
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
    if len(expected) != 3:
        raise ValueError(f"{runner}: missing or overlapping gs-alloc adapters")
    for addr, _, op in listing:
        branch = BRANCH.match(op)
        if branch and not leaf <= addr < leaf+length and leaf <= int(branch[2], 16) < leaf+length:
            if addr not in expected:
                raise ValueError(f"{runner}: unexpected incoming branch at {addr:#x}")
            expected.remove(addr)
    if expected:
        raise ValueError(f"{runner}: missing gs-alloc call")
    return evidence


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "gs-alloc-test.o":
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
    entry = vector_address(runner, system, nm, "_test_gs_alloc" if system == "macos" else "test_gs_alloc")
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
        raise ValueError("expected a gs-alloc image for each ISA")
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
