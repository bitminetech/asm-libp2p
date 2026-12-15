#!/usr/bin/env python3
"""Check the message-cache eviction function and both calling adapters."""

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
ENTRY = "libp2p_mc_drop_tail"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 23, "x86_64": 21, "riscv64": 26}
CALLERS = {
    "arm64": (
        ("libp2p_mc_put",
         "a9ae7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3 aa0103f4 aa0203f5 aa0303f6 aa0403f7 f9430b69 f942bf6a eb0a013f 54000263 aa1b03e0 9101a3e1 libp2p_mc_tail f94037e0 b40001c0 8b000360 f9401809 f90033e9 f94037e9 f90043e9 f942bf69 d37ff929 f90037e9 f942c769 f9003fe9 aa1b03e0 910183e1 libp2p_mc_drop_tail f9430778 aa1b03e0 910403e1 910423e2 910443e3 910463e4 libp2p_mc_args a9510fe2 8b020362 9b030b19 aa1903e0 aa0303e1 f90033e1 f90037ff f9003be1 aa0003e1 910183e0 libp2p_zero f9000334 91002320 aa1303e1 aa1403e2 f90063e4 f90067e5 f9006be6 f9006fe7 f90073e8 f90077e9 f9007bea f90053e1 f90057e0 f9005be2 f90033ff a907ffff f9405be3 b40004c3 d2800104 eb04007f 9a843064 f90037e4 f9003be4 f90047e4 f94053e1 910243e5 d2800003 38636826 382368a6 91000463 eb04007f 54ffff83 910183e0 910243e1 910263e2 libp2p_copy f94047e4 f94057e1 910263e5 d2800003 386368a6 38236826 91000463 eb04007f 54ffff83 f94053e5 f94057e6 8b0400a5 8b0400c6 f90053e5 f90057e6 f9405be5 cb0400a5 f9005be5 17ffffda f94053e1 f94057e0 d2800002 f94063e4 f94067e5 f9406be6 f9406fe7 f94073e8 f94077e9 f9407bea f9001735 f9001b36 f9001f37 f9431369 f9002329 d2800029 f9002729 91000321 91002320 910183e2 libp2p_hash f94033e0 aa0003e3 f942c360 8b000360 f942bf61 d37ff821 a9060fe1 f9003bf8 910183e1 libp2p_idx_add f9430769 91000529 f942bf6a eb0a013f 9a8923e9 f9030769 f9430b69 91000529 f9030b69 a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8d27bfd d65f03c0"),
        ("libp2p_mc_shift",
         "a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb f9431373 f9419774 aa1b03e0 9101a3e1 libp2p_mc_tail f94037e0 b4000260 8b000360 f9402009 8b140129 eb13013f 540001c8 f9401809 f90033e9 f94037e9 f90043e9 f942bf69 d37ff929 f90037e9 f942c769 f9003fe9 aa1b03e0 910183e1 libp2p_mc_drop_tail 17ffffea a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8c97bfd d65f03c0"),
    ),
    "x86_64": (
        ("libp2p_mc_put",
         "53 55 4154 4155 4156 4157 4881ece8000000 4889fb 4889f5 4989d4 4989cd 4c890424 498b8710060000 493b8778050000 7255 4c89ff 488d742428 libp2p_mc_tail 488b442428 4885c0 743e 4c01f8 488b4830 48894c2420 488b4c2428 48894c2440 498b8f78050000 4801c9 48894c2428 498b8f88050000 48894c2438 4c89ff 488d742420 libp2p_mc_drop_tail 498b8708060000 4889442408 4c89ff 488db424c0000000 488d9424c8000000 488d8c24d0000000 4c8d8424d8000000 libp2p_mc_args 488b9424d0000000 488b8c24d8000000 4c01fa 488b442408 480fafc1 4801d0 4889442410 4889c7 4889ce 4889742428 48c744243000000000 4889742438 4889fe 488d7c2428 libp2p_zero 488b442410 488928 488d7808 4889de 4889ea 4c89842488000000 4c898c2490000000 4c89942498000000 4c899c24a0000000 4889742468 48897c2470 4889542478 4889942480000000 48c744242800000000 48c744244000000000 48c744244800000000 4c8b542478 4d85d2 7472 41bb08000000 4d39da 4d0f42da 4c895c2430 4c895c2438 4c895c2450 488b742468 31c9 8a040e 88440c58 48ffc1 4c39d9 72f1 488d7c2428 488d742458 488d542460 libp2p_copy 4c8b5c2450 488b7c2470 31c9 8a440c60 88040f 48ffc1 4c39d9 72f1 4c015c2468 4c015c2470 4c295c2478 eb84 488b742468 488b7c2470 488b942480000000 4c8b842488000000 4c8b8c2490000000 4c8b942498000000 4c8b9c24a0000000 31c9 4889f8 488b442410 4c896028 4c896830 488b0c24 48894838 498b8f20060000 48894840 48c7404801000000 488d30 488d7808 488d542428 libp2p_hash 488b442428 4889c1 498bbf80050000 4c01ff 498bb778050000 48d1e6 4889742428 48894c2430 488b542408 4889542438 488d742428 libp2p_idx_add 498b8708060000 48ffc0 493b8778050000 7202 31c0 49898708060000 49ff8710060000 4881c4e8000000 415f 415e 415d 415c 5d 5b c3"),
        ("libp2p_mc_shift",
         "53 55 4154 4155 4156 4157 4883ec58 498b9f20060000 498baf28030000 4c89ff 488d742428 libp2p_mc_tail 488b442428 4885c0 744c 4c01f8 488b4840 4801e9 4839d9 773d 488b4830 48894c2420 488b4c2428 48894c2440 498b8f78050000 4801c9 48894c2428 498b8f88050000 48894c2438 4c89ff 488d742420 libp2p_mc_drop_tail eb9d 4883c458 415f 415e 415d 415c 5d 5b c3"),
    ),
    "riscv64": (
        ("libp2p_mc_put",
         "7169 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 84aa 892e 89b2 8a36 8aba 610cb283 578cb303 0262e963 8566 18ac libp2p_mc_tail 7566 c115 9566 03053283 f896 72e6 e916 578cb283 0286 fc96 588cb283 e516 8566 188c libp2p_mc_drop_tail 608cbb03 8566 0a0c 0a30 1214 1238 libp2p_mc_args 7612 76b2 9666 02db0bb3 9bb2 855e 85b6 f8ae fc82 e12e 85aa 1888 libp2p_zero 012bb023 008b8513 85a6 864a e9f2 edf6 f1fa f5fe f92e fd2a e1b2 f882 e502 e902 628e 06028063 4321 0062f363 8316 fc9a e11a ed1a 75ca 1108 006503b3 0005c283 00550023 0585 0505 fe751ae3 1888 110c 1130 libp2p_copy 636a 756a 112c 006583b3 0005c283 00550023 0585 0505 fe759ae3 fd2a 72ca 929a f916 628e 406282b3 e196 b745 75ca 756a 4601 6e4e 6eee 7f0e 7fae 033bb423 034bb823 035bbc23 620cb283 045bb023 4285 045bb423 85de 008b8513 1890 libp2p_hash 7546 86aa 580cb503 9566 578cb583 0586 f8ae fcb6 e15a 188c libp2p_idx_add 608cb283 0285 578cb303 0062e363 4281 605cb423 610cb283 0285 605cb823 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6155 8082"),
        ("libp2p_mc_shift",
         "7135 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 620cb483 328cb903 8566 18ac libp2p_mc_tail 7566 c905 9566 04053283 92ca 0254e363 03053283 f896 72e6 e916 578cb283 0286 fc96 588cb283 e516 8566 188c libp2p_mc_drop_tail b7e1 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 610d 8082"),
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
        raise ValueError(f"{runner}: missing mc-drop-tail call")
    return evidence


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "mc-drop-tail-test.o":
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
    entry = vector_address(runner, system, nm, "_test_mc_drop_tail" if system == "macos" else "test_mc_drop_tail")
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
        raise ValueError("expected a mc-drop-tail image for each ISA")
    image = bytes(images[isa]["entry"])
    offsets = {"arm64": (49296, 1776), "x86_64": (50816, 1744), "riscv64": (37136, 1392)}
    if len(image) != {"arm64": 92, "x86_64": 102, "riscv64": 104}[isa]:
        raise ValueError("incorrect mc-drop-tail extent")
    leaf = linked_address(runner, args.target, len(image), args.nm, ENTRY)
    if text_bytes(runner, leaf, len(image), args.objdump) != image:
        raise ValueError(f"{runner}: linked bytes disagree with {ENTRY}'s reviewed image")
    test_leaf = vector_address(args.vectors_runner, system, args.nm, ENTRY)
    callees = {}
    for name, distance in zip(("heap_free", "idx_del"), offsets[isa]):
        symbol = "libp2p_" + name
        body = bytes(images[isa][name])
        base = linked_address(runner, args.target, len(body), args.nm, symbol)
        test = vector_address(args.vectors_runner, system, args.nm, symbol)
        if not body or leaf - base != distance or test_leaf - test != distance:
            raise ValueError(f"{runner}: wrong relative address for {symbol}")
        for path, address in ((runner, base), (args.vectors_runner, test)):
            if text_bytes(path, address, len(body), args.objdump) != body:
                raise ValueError(f"{path}: wrong callee image for {symbol}")
        callees[symbol] = {"address": base, "image_sha256": hashlib.sha256(body).hexdigest()}
    check_vector_entry(args.vectors_runner, system, isa, image, args.nm, args.objdump)
    listing = disassembly(runner, args.objdump, isa)
    decoded = tuple(op for address, _, op in listing if leaf <= address < leaf + len(image))
    if len(decoded) != LENGTHS[isa]:
        raise ValueError(f"{runner}: unexpected decoded instructions {decoded}")
    print(json.dumps({
        "target": args.target, "entry": ENTRY, "address": leaf, "callees": callees,
        "image_bytes": len(image), "decoded_instructions": len(decoded),
        "image_sha256": hashlib.sha256(image).hexdigest(),
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "vectors_sha256": hashlib.sha256(args.vectors_runner.read_bytes()).hexdigest(),
        "calls": caller_edge(runner, args.target, isa, leaf, len(image), args.nm, listing, args.objdump),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
