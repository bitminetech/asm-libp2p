#!/usr/bin/env python3
"""Check the index deletion leaf and both cache eviction adapters."""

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
ENTRY = "libp2p_idx_del"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 65, "x86_64": 64, "riscv64": 71}
CALLERS = {
    "arm64": (
        ("libp2p_seen_drop_tail",
         "a9b87bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb f9430373 b40002d3 f942ff74 f942b375 8b150294 cb130294 9ad50a89 9b15d134 aa1b03e0 910183e1 9101a3e2 9101c3e3 9101e3e4 libp2p_seen_args f94033e0 f9403be2 8b000360 8b020362 f9003bf4 9101a3e1 libp2p_idx_del d1000673 f9030373 a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8c87bfd d65f03c0"),
        ("libp2p_mc_drop_tail",
         "a9b87bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa1b03e0 910183e1 libp2p_mc_tail a94653f3 b4000313 8b130373 f9401a60 f90033e0 aa1b03e0 910183e1 libp2p_heap_free f900267f aa1b03e0 910183e1 9101a3e2 9101c3e3 9101e3e4 libp2p_mc_args f94033e0 f9403be2 8b000360 8b020362 f9003bf4 9101a3e1 libp2p_idx_del f9430b69 d1000529 f9030b69 a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8c87bfd d65f03c0"),
    ),
    "x86_64": (
        ("libp2p_seen_drop_tail",
         "53 55 4154 4155 4156 4157 4883ec48 498b9f00060000 4885db 7461 498b87f8050000 498b8f60050000 4801c8 4829d8 31d2 48f7f1 4889d5 4c89ff 488d742420 488d542428 488d4c2430 4c8d442438 libp2p_seen_args 488b7c2420 488d742428 488b542430 48896c2430 4c01ff 4c01fa libp2p_idx_del 48ffcb 49899f00060000 4883c448 415f 415e 415d 415c 5d 5b c3"),
        ("libp2p_mc_drop_tail",
         "53 55 4154 4155 4156 4157 4883ec48 4c89ff 488d742420 libp2p_mc_tail 488b5c2420 4885db 7468 4c01fb 488b6c2428 488b7b30 48897c2440 4c89ff 488d742440 libp2p_heap_free 48c7434800000000 4c89ff 488d742420 488d542428 488d4c2430 4c8d442438 libp2p_mc_args 488b7c2420 488d742428 488b542430 48896c2430 4c01ff 4c01fa libp2p_idx_del 49ff8f10060000 4883c448 415f 415e 415d 415c 5d 5b c3"),
    ),
    "riscv64": (
        ("libp2p_seen_drop_tail",
         "7175 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 600cb483 cc85 5f8cb903 560cb983 994e 40990933 03397933 8566 188c 18b0 0114 0138 libp2p_seen_args 7546 18ac 660a e14a 9566 9666 libp2p_idx_del 14fd 609cb023 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6149 8082"),
        ("libp2p_mc_drop_tail",
         "7175 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 8566 188c libp2p_mc_tail 74c6 cc9d 94e6 7966 7888 f4aa 8566 10ac libp2p_heap_free 0404b423 8566 188c 18b0 0114 0138 libp2p_mc_args 7546 18ac 660a e14a 9566 9666 libp2p_idx_del 610cb283 12fd 605cb823 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6149 8082"),
    ),
}


def caller_edge(runner, target, isa, leaf, length, nm, listing, objdump):
    locations = {addr: j for j, (addr, _, _) in enumerate(listing)}
    expected = set()
    evidence = []
    for name, pattern in CALLERS[isa]:
        start = linked_address(runner, target, 1, nm, name)
        first = locations[start]
        cursor = start
        for j, pin in enumerate(pattern.split()):
            addr, raw, decoded = listing[first+j]
            if addr != cursor:
                raise ValueError(f"{runner}: instruction gap in {name}")
            enc = bytes.fromhex(raw)
            cursor += len(enc)
            if not pin.startswith("libp2p_"):
                if raw != pin:
                    raise ValueError(f"{runner}: changed adapter in {name}+{addr-start}")
                continue
            dest = linked_address(runner, target, 1, nm, pin)
            branch = BRANCH.match(decoded)
            if not branch or branch[1] not in CALL_OPS or int(branch[2], 16) != dest or call_target(
                    isa, addr, enc if isa == "x86_64" else enc[::-1]) != dest:
                raise ValueError(f"{runner}: mismatched call to {pin} in {name}")
            if pin == ENTRY:
                expected.add(addr)
                evidence.append(dict(caller=name, offset=addr-start, resume=cursor-start))
    if len(expected) != 2:
        raise ValueError(f"{runner}: overlapping entry adapters")
    for addr, _, op in listing:
        branch = BRANCH.match(op)
        if branch and not leaf <= addr < leaf+length and leaf <= int(branch[2], 16) < leaf+length:
            if addr not in expected:
                raise ValueError(f"{runner}: unexpected incoming branch at {addr:#x}")
            expected.remove(addr)
    if expected:
        raise ValueError(f"{runner}: missing idx-del call")
    return evidence


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "idx-del-test.o":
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
    entry = vector_address(runner, system, nm, "_test_idx_del" if system == "macos" else "test_idx_del")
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
        raise ValueError("expected an idx-del image for each ISA")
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
