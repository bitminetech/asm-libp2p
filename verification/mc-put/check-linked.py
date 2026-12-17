#!/usr/bin/env python3
"""Check the linked message cache insertion, its callers and all callee images."""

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
ENTRY = "libp2p_mc_put"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 60, "x86_64": 57, "riscv64": 58}
CALLEES = {
    "mc_drop_tail": ("libp2p_mc_drop_tail", None, {
        "arm64": (36, -96),
        "x86_64": (33, -112),
        "riscv64": (32, -112),
    }),
    "idx_add": ("libp2p_idx_add", None, {
        "arm64": (60, -1968),
        "x86_64": (54, -1936),
        "riscv64": (56, -1584),
    }),
    "heap_free": ("libp2p_heap_free", "libp2p_mc_drop_tail", {
        "arm64": (28, -49296),
        "x86_64": (26, -50816),
        "riscv64": (32, -37136),
    }),
    "idx_del": ("libp2p_idx_del", "libp2p_mc_drop_tail", {
        "arm64": (80, -1776),
        "x86_64": (92, -1744),
        "riscv64": (88, -1392),
    }),
}

# Pin the frame, the entire request adapter and the continuation in each caller.
CALLS = {
    "arm64": (
        ("libp2p_on_publish", "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10983ff", 1040,
         "91006260 f9400a61 aa1503e2 aa1603e3 f9402264 f90057e1 f9006be2 f9006fe3 f90073e4 f9431369 f90077e9 a90b7fff a90c7fff 9102c3e2 d2800009 b40000c1 3869680a 3829684a 91000529 eb01013f 54ffff83 aa0203e0 9102a3e1 9101c3e2 libp2p_hash aa1b03e0 910183e1 9101a3e2 910283e3 910263e4 libp2p_mc_args f94037e9 f943076a f9003fea f90043ff a908abe9 f9430b69 f942bf6b eb0b013f 54000103 aa1b03e0 9103c3e1 libp2p_mc_tail f9407be9 8b090369 f9401929 f90043e9 f94053e9 f9403fea f9404feb 9b0b2549 f90053e9 aa1b03e0 910183e1", "97ffe5f7 f941af69 b40000e9 fd41d760"),
        ("libp2p_on_validation", "a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 496,
         "9100e280 f9401a81 f9400a82 f9400e83 f9401284 f90057e1 f9006be2 f9006fe3 f90073e4 f9431369 f90077e9 a90b7fff a90c7fff 9102c3e2 d2800009 b40000c1 3869680a 3829684a 91000529 eb01013f 54ffff83 aa0203e0 9102a3e1 9101c3e2 libp2p_hash aa1b03e0 910183e1 9101a3e2 910283e3 910263e4 libp2p_mc_args f94037e9 f943076a f9003fea f90043ff a908abe9 f9430b69 f942bf6b eb0b013f 54000103 aa1b03e0 9103c3e1 libp2p_mc_tail f9407be9 8b090369 f9401929 f90043e9 f94053e9 f9403fea f9404feb 9b0b2549 f90053e9 aa1b03e0 910183e1", "f9400a80 f90033e0 f9003be3 aa1b03e0"),
    ),
    "x86_64": (
        ("libp2p_on_publish", "53 55 4154 4155 4156 4157 4881ec48020000", 1218,
         "488d7b18 488b7310 4c89e2 4c89e9 4c8b4340 4889742468 4889942490000000 48898c2498000000 4c898424a0000000 498b8720060000 48898424a8000000 31c0 4889442470 4889442478 4889842480000000 4889842488000000 4885f6 740f 8a0c07 884c0470 48ffc0 4839f0 72f1 488d7c2470 488d742468 488d542430 libp2p_hash 4c89ff 488d742420 488d542428 488d4c2460 4c8d442458 libp2p_mc_args 488b442428 498b8f08060000 48894c2438 48c744244000000000 4889442448 48894c2450 498b8710060000 493b8778050000 7222 4c89ff 488db424b0000000 libp2p_mc_tail 488b8424b0000000 498b440730 4889442440 488b442438 480faf442458 4801442460 4c89ff 488d742420", "e8d4b8ffff 4983bf5803000000 7417 f2410f1087a8030000"),
        ("libp2p_on_validation", "53 55 4154 4155 4156 4157 4881ecc8000000", 598,
         "488d7d38 488b7530 488b5510 488b4d18 4c8b4520 4889742468 4889942490000000 48898c2498000000 4c898424a0000000 498b8720060000 48898424a8000000 31c0 4889442470 4889442478 4889842480000000 4889842488000000 4885f6 740f 8a0c07 884c0470 48ffc0 4839f0 72f1 488d7c2470 488d742468 488d542430 libp2p_hash 4c89ff 488d742420 488d542428 488d4c2460 4c8d442458 libp2p_mc_args 488b442428 498b8f08060000 48894c2438 48c744244000000000 4889442448 48894c2450 498b8710060000 493b8778050000 7222 4c89ff 488db424b0000000 libp2p_mc_tail 488b8424b0000000 498b440730 4889442440 488b442438 480faf442458 4801442460 4c89ff 488d742420", "488b7d10 48897c2420 4889742430 4889542438"),
    ),
    "riscv64": (
        ("libp2p_on_publish", "d7010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 696,
         "01848513 688c 864e 86d2 60b8 fd2e f1b2 f5b6 f9ba 620cb283 fd96 e182 e582 e982 ed82 0190 c989 00054283 00560023 0505 0605 15fd f9ed 0188 192c 0110 libp2p_hash 8566 188c 18b0 1914 1138 libp2p_mc_args 72e6 608cb303 e51a e902 ed16 f11a 610cb283 578cb303 0062eb63 8566 020c libp2p_mc_tail 6292 92e6 0302b283 e916 72ca 632a 73aa 02730333 929a f916 8566 188c", "d35fa0ef 358cb283 00028a63 3a8cb507"),
        ("libp2p_on_validation", "716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 370,
         "03890513 03093583 01093603 01893683 02093703 fd2e f1b2 f5b6 f9ba 620cb283 fd96 e182 e582 e982 ed82 0190 c989 00054283 00560023 0505 0605 15fd f9ed 0188 192c 0110 libp2p_hash 8566 188c 18b0 1914 1138 libp2p_mc_args 72e6 608cb303 e51a e902 ed16 f11a 610cb283 578cb303 0062eb63 8566 020c libp2p_mc_tail 6292 92e6 0302b283 e916 72ca 632a 73aa 02730333 929a f916 8566 188c", "01093503 f8aa e136 8566"),
    ),
}


def caller_edge(runner, target, isa, leaf, length, nm, listing):
    indices = {address: index for index, (address, _, _) in enumerate(listing)}
    expected = {}
    for symbol, frame, offset, setup, after in CALLS[isa]:
        caller = linked_address(runner, target, 1, nm, symbol)
        prefix, args, suffix = frame.split(), setup.split(), after.split()
        start, site = indices[caller], indices[caller + offset]
        expected[caller + offset] = (symbol, offset, setup, after)
        for pos, expected_op in enumerate(args):
            if expected_op.startswith("libp2p_"):
                address, raw, _ = listing[site-len(args)+pos]
                encoded = bytes.fromhex(raw)
                dest = linked_address(runner, target, 1, nm, expected_op)
                if call_target(isa, address, encoded if isa == "x86_64" else encoded[::-1]) != dest:
                    raise ValueError(f"{runner}: {symbol} does not call {expected_op}")
                args[pos] = raw
        if ([raw for _, raw, _ in listing[start:start + len(prefix)]] != prefix
                or [raw for _, raw, _ in listing[site - len(args):site]] != args
                or [raw for _, raw, _ in listing[site + 1:site + 1 + len(suffix)]] != suffix):
            raise ValueError(f"{runner}: changed message cache request or continuation in {symbol}")

    edges = []
    for index, (address, encoding, operation) in enumerate(listing):
        if leaf <= address < leaf + length:
            continue
        branch = BRANCH.match(operation)
        if not branch or not leaf <= int(branch[2], 16) < leaf + length:
            continue
        if int(branch[2], 16) != leaf or branch[1] not in CALL_OPS or address not in expected:
            raise ValueError(f"{runner}: unexpected branch into {ENTRY} at {address:#x}")
        size = 5 if isa == "x86_64" else 4
        encoded = bytes.fromhex(encoding)
        encoded = encoded if isa == "x86_64" else encoded[::-1]
        if len(encoded) != size or call_target(isa, address, encoded) != leaf:
            raise ValueError(f"{runner}: encoded call at {address:#x} does not reach {ENTRY}")
        symbol, offset, setup, after = expected.pop(address)
        edges.append({"caller": symbol, "offset": offset,
                      "setup": setup, "result": after})
    if expected:
        raise ValueError(f"{runner}: missing the original calls to {ENTRY}")
    return edges


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "mc-put-test.o":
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
    entry = vector_address(runner, system, nm, "_test_mc_put" if system == "macos" else "test_mc_put")
    if text_bytes(runner, leaf, len(model), objdump) != model:
        raise ValueError(f"{runner}: vector executable has different {ENTRY} bytes")
    instructions = disassembly(runner, objdump, isa, f"--start-address={entry:#x}",
                               f"--stop-address={entry + 8:#x}")
    branch = BRANCH.match(instructions[0][2]) if instructions and instructions[0][0] == entry else None
    if not branch or branch[1] not in {"b", "j", "jmp", "jmpq"} or int(branch[2], 16) != leaf:
        raise ValueError(f"{runner}: direct test must tail-branch to {ENTRY}")


def check_callees(runner, isa, start, resolve, objdump, models):
    results = {}
    for key, (name, parent, axes) in CALLEES.items():
        model = bytes(models[key + "-" + isa])
        callee = resolve(name, len(model))
        offset, distance = axes[isa]
        origin = results[parent]["address"] if parent else start
        if callee != origin + distance:
            raise ValueError(f"{runner}: {name} moved from its bound address")
        sites = [origin + offset]
        for site in sites:
            encoded = text_bytes(runner, site, 5 if isa == "x86_64" else 4, objdump)
            if call_target(isa, site, encoded) != callee:
                raise ValueError(f"{runner}: instruction at {site:#x} does not call {name}")
        if text_bytes(runner, callee, len(model), objdump) != model:
            raise ValueError(f"{runner}: {name} image mismatch")
        results[name] = dict(address=callee, calls=sites, image_sha256=hashlib.sha256(model).hexdigest())
    return results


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
    if set(images) != set(CALLS) | {key + "-" + axis for key in CALLEES for axis in CALLS}:
        raise ValueError("expected message cache insertion and callee images for each ISA")
    image = bytes(images[isa])
    leaf = linked_address(runner, args.target, len(image), args.nm, ENTRY)
    if text_bytes(runner, leaf, len(image), args.objdump) != image:
        raise ValueError(f"{runner}: linked bytes disagree with {ENTRY}'s reviewed image")
    check_vector_entry(args.vectors_runner, system, isa, image, args.nm, args.objdump)
    callee = check_callees(runner, isa, leaf,
        lambda name, size: linked_address(runner, args.target, size, args.nm, name), args.objdump, images)
    vector = args.vectors_runner
    vector_callee = check_callees(vector, isa, vector_address(vector, system, args.nm, ENTRY),
        lambda name, size: vector_address(vector, system, args.nm, name), args.objdump, images)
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
        "callee": callee, "vector_callee": vector_callee,
        "calls": caller_edge(runner, args.target, isa, leaf, len(image), args.nm, listing),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
