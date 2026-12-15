#!/usr/bin/env python3
"""Check the seen-ring eviction leaf and both calling adapters."""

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
ENTRY = "libp2p_seen_drop_tail"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 71, "x86_64": 70, "riscv64": 77}
CALLERS = {
    "arm64": (
        ("libp2p_seen_add",
         "a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3 aa0103f4 aa0203f5 aa0303f6 f9430369 f942b36a eb0a013f 540002a3 aa1b03e0 910183e1 9101a3e2 9101c3e3 9101e3e4 libp2p_seen_args f942ff69 f943036a f942b36b eb0a0129 8b0b012a 9a8a2129 f94033e0 f9403be2 8b000360 8b020362 f9003be9 9101a3e1 91180363 libp2p_seen_drop_tail f942ff77 f942af78 8b180378 d2800c09 9b0962f8 aa1803e0 d2800c01 f90033e1 f90037ff f9003be1 aa0003e1 910183e0 libp2p_zero f9000314 91002300 aa1303e1 aa1403e2 f90063e4 f90067e5 f9006be6 f9006fe7 f90073e8 f90077e9 f9007bea f90053e1 f90057e0 f9005be2 f90033ff a907ffff f9405be3 b40004c3 d2800104 eb04007f 9a843064 f90037e4 f9003be4 f90047e4 f94053e1 910243e5 d2800003 38636826 382368a6 91000463 eb04007f 54ffff83 910183e0 910243e1 910263e2 libp2p_copy f94047e4 f94057e1 910263e5 d2800003 386368a6 38236826 91000463 eb04007f 54ffff83 f94053e5 f94057e6 8b0400a5 8b0400c6 f90053e5 f90057e6 f9405be5 cb0400a5 f9005be5 17ffffda f94053e1 f94057e0 d2800002 f94063e4 f94067e5 f9406be6 f9406fe7 f94073e8 f94077e9 f9407bea f9400b89 f9001709 f9001b16 b9004315 91000301 91002300 9101c3e2 libp2p_hash f9403be0 f9003be0 91158360 910183e1 libp2p_seen_args_keep f94033e0 8b000360 f9003ff7 9101a3e1 libp2p_idx_add f942ff69 91000529 f942b36a eb0a013f 9a8923e9 f902ff69 f9430369 91000529 f9030369 aa1803e0 a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8d07bfd d65f03c0"),
        ("libp2p_seen_expire",
         "a9b87bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb f9400b93 f9419f74 aa1b03e0 910183e1 libp2p_seen_tail b50003a0 f94033e0 b4000360 8b000360 f9401409 8b140129 eb13013f 540002c8 aa1b03e0 910183e1 9101a3e2 9101c3e3 9101e3e4 libp2p_seen_args f942ff69 f943036a f942b36b eb0a0129 8b0b012a 9a8a2129 f94033e0 f9403be2 8b000360 8b020362 f9003be9 9101a3e1 91180363 libp2p_seen_drop_tail 17ffffe1 a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8c87bfd d65f03c0"),
    ),
    "x86_64": (
        ("libp2p_seen_add",
         "53 55 4154 4155 4156 4157 4881ecc8000000 4889fb 4889f5 4989d4 4989cd 498b8700060000 493b8760050000 7261 4c89ff 488d742420 488d542428 488d4c2430 4c8d442438 libp2p_seen_args 498b87f8050000 492b8700060000 4889c1 48c1f93f 49238f60050000 4801c8 488b7c2420 488d742428 488b542430 4889442430 4c01ff 4c01fa 498d8f00060000 libp2p_seen_drop_tail 498b87f8050000 48890424 486bc060 49038758050000 4c01f8 4889442408 4889c7 be60000000 4889742428 48c744243000000000 4889742438 4889fe 488d7c2428 libp2p_zero 488b442408 488928 488d7808 4889de 4889ea 4c89842488000000 4c898c2490000000 4c89942498000000 4c899c24a0000000 4889742468 48897c2470 4889542478 4889942480000000 48c744242800000000 48c744244000000000 48c744244800000000 4c8b542478 4d85d2 7472 41bb08000000 4d39da 4d0f42da 4c895c2430 4c895c2438 4c895c2450 488b742468 31c9 8a040e 88440c58 48ffc1 4c39d9 72f1 488d7c2428 488d742458 488d542460 libp2p_copy 4c8b5c2450 488b7c2470 31c9 8a440c60 88040f 48ffc1 4c39d9 72f1 4c015c2468 4c015c2470 4c295c2478 eb84 488b742468 488b7c2470 488b942480000000 4c8b842488000000 4c8b8c2490000000 4c8b942498000000 4c8b9c24a0000000 31c9 4889f8 488b442408 498b4e10 48894828 4c896830 44896040 488b442408 488d30 488d7808 488d542438 libp2p_hash 488b442438 4889442438 498dbf60050000 488d742428 libp2p_seen_args_keep 488b7c2428 4c01ff 488b1424 4889542440 488d742430 libp2p_idx_add 498b87f8050000 48ffc0 493b8760050000 7202 31c0 498987f8050000 49ff8700060000 488b442408 4881c4c8000000 415f 415e 415d 415c 5d 5b c3"),
        ("libp2p_seen_expire",
         "53 55 4154 4155 4156 4157 4883ec48 498b5e10 498baf38030000 4c89ff 488d742420 libp2p_seen_tail 4885c0 757f 488b442420 4885c0 7475 4c01f8 488b4828 4801e9 4839d9 7766 4c89ff 488d742420 488d542428 488d4c2430 4c8d442438 libp2p_seen_args 498b87f8050000 492b8700060000 4889c1 48c1f93f 49238f60050000 4801c8 488b7c2420 488d742428 488b542430 4889442430 4c01ff 4c01fa 498d8f00060000 libp2p_seen_drop_tail e96fffffff 4883c448 415f 415e 415d 415c 5d 5b c3"),
    ),
    "riscv64": (
        ("libp2p_seen_add",
         "716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 84aa 892e 89b2 8a36 600cb283 560cb303 0462e063 8566 188c 18b0 0114 0138 libp2p_seen_args 5f8cb283 600cb303 560cb383 406282b3 43f2d313 00737333 929a 7546 18ac 660a e116 9566 9666 600c8693 libp2p_seen_drop_tail 5f8cba83 558cbb03 9b66 06000293 025a82b3 9b16 855a 06000593 f8ae fc82 e12e 85aa 1888 libp2p_zero 012b3023 008b0513 85a6 864a e9f2 edf6 f1fa f5fe f92e fd2a e1b2 f882 e502 e902 628e 06028063 4321 0062f363 8316 fc9a e11a ed1a 75ca 1108 006503b3 0005c283 00550023 0585 0505 fe751ae3 1888 110c 1130 libp2p_copy 636a 756a 112c 006583b3 0005c283 00550023 0585 0505 fe759ae3 fd2a 72ca 929a f916 628e 406282b3 e196 b745 75ca 756a 4601 6e4e 6eee 7f0e 7fae 010d3283 025b3423 034b3823 053b2023 85da 008b0513 0110 libp2p_hash 650a e12a 560c8513 188c libp2p_seen_args_keep 7546 9566 e556 18ac libp2p_idx_add 5f8cb283 0285 560cb303 0062e363 4281 5e5cbc23 600cb283 0285 605cb023 855a 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6151 8082"),
        ("libp2p_seen_expire",
         "7175 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 010d3483 338cb903 8566 188c libp2p_seen_tail e921 7546 c531 9566 02853283 92ca 0454e163 8566 188c 18b0 0114 0138 libp2p_seen_args 5f8cb283 600cb303 560cb383 406282b3 43f2d313 00737333 929a 7546 18ac 660a e116 9566 9666 600c8693 libp2p_seen_drop_tail b76d 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6149 8082"),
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
        raise ValueError(f"{runner}: missing seen-drop-tail call")
    return evidence


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "seen-drop-tail-test.o":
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
    entry = vector_address(runner, system, nm, "_test_seen_drop_tail" if system == "macos" else "test_seen_drop_tail")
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
        raise ValueError("expected a seen-drop-tail image for each ISA")
    image = bytes(images[isa])
    leaf = linked_address(runner, args.target, len(image), args.nm, ENTRY)
    if text_bytes(runner, leaf, len(image), args.objdump) != image:
        raise ValueError(f"{runner}: linked bytes disagree with {ENTRY}'s reviewed image")
    body = image[15 if isa == "x86_64" else 24:]
    inner = linked_address(runner, args.target, len(body), args.nm, "libp2p_idx_del")
    if text_bytes(runner, inner, len(body), args.objdump) != body:
        raise ValueError(f"{runner}: inlined deletion differs from the standalone function")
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
