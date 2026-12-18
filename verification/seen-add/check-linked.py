#!/usr/bin/env python3
"""Check the linked seen-cache insertion, its callers and all callee images."""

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
ENTRY = "libp2p_seen_add"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 63, "x86_64": 58, "riscv64": 63}
CALLEES = {
    "seen_drop_tail": ("libp2p_seen_drop_tail", None, {
        "arm64": (60, 46144),
        "x86_64": (58, 49360),
        "riscv64": (56, 36048),
    }),
    "idx_add": ("libp2p_idx_add", None, {
        "arm64": (84, -720),
        "x86_64": (79, -624),
        "riscv64": (80, -608),
    }),
}

# Pin both adapters from ID staging to insertion and check the return use.
CALLS = {
    "arm64": (
        ("libp2p_on_publish", "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10983ff", 820,
         "d2800023 f9004fe1 f9006be2 f90067e3 f9400b89 f90063e9 a90a7fff a90b7fff 910283e2 d2800009 b40000c1 3869680a 3829684a 91000529 eb01013f 54ffff83 aa0203e0 910263e1 9101c3e2 libp2p_hash 91158360 910183e1 libp2p_seen_args_keep f94037e9 f942ff6a f9003fea a9082be9 d2800c09 f9004be9 aa1b03e0 910183e1 910363e2", "91006260 f9400a61 aa1503e2 aa1603e3"),
        ("libp2p_on_message_id", "a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 788,
         "d2800003 f9004fe1 f9006be2 f90067e3 f9400b89 f90063e9 a90a7fff a90b7fff 910283e2 d2800009 b40000c1 3869680a 3829684a 91000529 eb01013f 54ffff83 aa0203e0 910263e1 9101c3e2 libp2p_hash 91158360 910183e1 libp2p_seen_args_keep f94037e9 f942ff6a f9003fea a9082be9 d2800c09 f9004be9 aa1b03e0 910183e1 910363e2", "f9406fe9 f9002e89 52800049 b9000689"),
    ),
    "x86_64": (
        ("libp2p_on_publish", "53 55 4154 4155 4156 4157 4881ec48020000", 945,
         "4889742458 4889942490000000 48898c2488000000 498b4610 4889842480000000 31c0 4889442460 4889442468 4889442470 4889442478 4885f6 740f 8a0c07 884c0460 48ffc0 4839f0 72f1 488d7c2460 488d742458 488d542430 libp2p_hash 498dbf60050000 488d742420 libp2p_seen_args_keep 488b442428 498b8ff8050000 48894c2438 4889442440 48894c2448 48c744245060000000 4c89ff 488d742420 488d942498000000", "488d7b18 488b7310 4c89e2 4c89e9"),
        ("libp2p_on_message_id", "53 55 4154 4155 4156 4157 4881ecc8000000", 885,
         "4889742458 4889942490000000 48898c2488000000 498b4610 4889842480000000 31c0 4889442460 4889442468 4889442470 4889442478 4885f6 740f 8a0c07 884c0460 48ffc0 4839f0 72f1 488d7c2460 488d742458 488d542430 libp2p_hash 498dbf60050000 488d742420 libp2p_seen_args_keep 488b442428 498b8ff8050000 48894c2438 4889442440 48894c2448 48c744245060000000 4c89ff 488d742420 488d942498000000", "488b842498000000 48894558 c7450402000000 498db668120300"),
    ),
    "riscv64": (
        ("libp2p_on_publish", "d7010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 552,
         "f52e f1b2 edb6 010d3283 e996 f902 fd02 e182 e582 1910 c989 00054283 00560023 0505 0605 15fd f9ed 1908 112c 0110 libp2p_hash 560c8513 188c libp2p_seen_args_keep 72e6 5f8cb303 e51a e916 ed1a 06000293 f116 8566 188c 11b0", "01848513 688c 864e 86d2"),
        ("libp2p_on_message_id", "716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 520,
         "f52e f1b2 edb6 010d3283 e996 f902 fd02 e182 e582 1910 c989 00054283 00560023 0505 0605 15fd f9ed 1908 112c 0110 libp2p_hash 560c8513 188c libp2p_seen_args_keep 72e6 5f8cb303 e51a e916 ed1a 06000293 f116 8566 188c 11b0", "72ae 04593c23 4289 00592223"),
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
            raise ValueError(f"{runner}: changed seen-cache request or continuation in {symbol}")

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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "seen-add-test.o":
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
    entry = vector_address(runner, system, nm, "_test_seen_add" if system == "macos" else "test_seen_add")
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
        raise ValueError("expected seen-cache insertion and callee images for each ISA")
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
