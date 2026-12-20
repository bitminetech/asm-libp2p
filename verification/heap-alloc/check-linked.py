#!/usr/bin/env python3
"""Check the heap allocator and its five incoming adapters."""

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
        ("libp2p_conn_new", "a9bb7bfd 910003fd a90107e0 f90013e2 aa0003e1 f9428823 f9428c24 a90293e3 d280d203 f9001fe3 9100a3e0", (
            ((48,), "f94013e2 f9400043 b40004c3 a94107e0 f9400024 f276009f 54000281 d2a00024 91004084 f90023e4 910103e1 910123e2 libp2p_heap_alloc "
             "a94107e0 f94013e2 f9400043 f94027e5 b50000e5"),
        )),
        ("libp2p_on_open_stream", "a9b87bfd 910003fd f9000be0 f9000fe1 f90013e2", (
            ((108,), "f9400fe1 f9401025 f90023e5 d2801106 9b067ca5 f9002be5 910143e1 9100e3e2 libp2p_heap_alloc f9401fe2 b40003e2"),
        )),
        ("libp2p_gossip_rx", "a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            ((148,), "f90033e0 aa1b03e0 910183e1 9101a3e2 libp2p_heap_alloc f94037e0"),
        )),
        ('libp2p_rpc_msg', 'a9bf7bfd 910003fd d109c3ff f9000be0 f9000fe1 f90013e2', (((656,), '8b0100a5 f900f3e5 f900f7e7 8b0700c6 f900fbe6 f9400be0 910143e1 910763e2 libp2p_heap_alloc f940efe5 f10000bf 54000940'),)),
        ("libp2p_on_publish", "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10983ff", (
            ((376,), "f90033e0 aa1b03e0 910183e1 9101a3e2 libp2p_heap_alloc f94037e0"),
        )),
    ),
    "x86_64": (
        ("libp2p_conn_new", "4883ec48 48893c24 4889742408 4889542410 4889fe 488b8610050000 4889442418 488b8618050000 4889442420 48c744242890060000 488d7c2418", (
            ((64,), "488b542410 488b02 4885c0 0f84ba000000 488b3c24 488b742408 48f70600040000 7554 48c744243010000100 488d742430 488d542438 libp2p_heap_alloc "
             "488b3c24 488b742408 488b542410 488b02 488b4c2438 4885c9 7514"),
        )),
        ("libp2p_on_open_stream", "4881ec98000000 48897c2420 4889742428 4889542430 48c7c106000000", (
            ((132,), "488b742428 4c8b4e20 4c894c2450 49c7c288000000 4d0fafca 4c894c2460 488d742460 488d542448 libp2p_heap_alloc 488b542448 4885d2 0f849f000000"),
        )),
        ("libp2p_gossip_rx", "53 55 4154 4155 4156 4157 4881ecc8000000", (
            ((198,), "48897c2420 4c89ff 488d742420 488d542428 libp2p_heap_alloc 488b442428"),
        )),
        ('libp2p_rpc_msg', '4881ec88020000 48897c2410 4889742418 4889542420 48894c2428', (((806,), '4901f1 4c898c24e0010000 4c899c24e8010000 4d01da 4c899424f0010000 488b7c2410 488d742450 488d9424d8010000 libp2p_heap_alloc 4c8b8c24d8010000 4983f900 0f844e010000'),)),
        ("libp2p_on_publish", "53 55 4154 4155 4156 4157 4881ec48020000", (
            ((381,), "48897c2420 4c89ff 488d742420 488d542428 libp2p_heap_alloc 488b442428"),
        )),
    ),
    "riscv64": (
        ("libp2p_conn_new", "fb010113 00113023 00a13823 00b13c23 02c13023 00050593 5105b683 02d13423 5185b683 02d13823 69000693 02d13c23 02810513", (
            ((56,), "02013603 00063683 0a068463 01013503 01813583 0005b703 40077713 04071c63 00010737 01070713 04e13023 04010593 04810613 libp2p_heap_alloc "
             "01013503 01813583 02013603 00063683 04813703"),
        )),
        ("libp2p_on_open_stream", "f8010113 00113423 00a13823 00b13c23 02c13023", (
            ((108,), "01813583 0205b783 04f13023 08800813 030787b3 04f13823 05010593 03810613 libp2p_heap_alloc 03813603 06060e63"),
        )),
        ("libp2p_gossip_rx", "716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            ((138,), "f8aa 8566 188c 18b0 libp2p_heap_alloc 7566"),
        )),
        ('libp2p_rpc_msg', 'd8010113 00113423 00a13823 00b13c23 02c13023 02d13423', (((668,), '00b787b3 1ef13023 1f113423 01180833 1f013823 01013503 05010593 1d810613 libp2p_heap_alloc 1d813783 10078e63 01013703'),)),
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
    if len(expected) != 5:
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
