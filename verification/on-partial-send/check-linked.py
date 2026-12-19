#!/usr/bin/env python3
"""Check the linked partial send handler, its caller and all callee images."""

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
ENTRY = "libp2p_on_partial_send"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 61, "x86_64": 57, "riscv64": 64}
CALLEES = {
    "topic_find": ("libp2p_topic_find", {
        "arm64": ([120], -22512),
        "x86_64": ([146], -23872),
        "riscv64": ([124], -16816),
    }),
    "gs_send_partial": ("libp2p_gs_send_partial", {
        "arm64": ([228], 27184),
        "x86_64": ([259], 29520),
        "riscv64": ([236], 22064),
    }),
}

# Verify the complete event adapter, including both candidate field lists.
CALLS = {
    "arm64": (
        ("libp2p_event", "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb f9400409", 1100,
         "f9400c01 f104003f 54fff7a8 91070385 f90000a1 aa0003f3 f9400803 f9401804 a91110a3 9100e006 910040a0 d2800003 eb01007f 540000a2 386368c4 38236804 91000463 17fffffb aa0503e1 910020a2 97ffa416 aa1b03e0 91070381 aa1303e2 d2800705 f9400c43 d2800144 f900ac24 f900b023 f900b425 f900f824 f900fc23 f9010025 8b0300a5 91001ca5 927df0a5 f9401043 d2800244 f900b824 f900bc23 f900c025 f9010424 f9010823 f9010c25 8b0300a5 91001ca5 927df0a5 f9401446 f9009026 d2800004 f900d024 f9011c24 f9012824 b4000106 d2800444 f900c424 f900c826 f900cc25 f9011c24 f9012026 f9012425 8b0600a5 91001ca5 927df0a5 f9401843 d2800344 f9011024 f9011423 f9011825", "17ffff79"),
    ),
    "x86_64": (
        ("libp2p_event", "4883ec08 488b4708", 1105,
         "488b7718 4881fe00010000 0f87f2feffff 4d8d86c0010000 498930 48893c24 488b4710 49898010010000 488b4730 49898018010000 31c9 4839f1 730e 8a440f38 4188440810 48ffc1 ebed 498d7810 4c89c6 498d5008 e8567efeff 4c89ff 498db6c0010000 488b1424 49c7c038000000 488b4218 48c7c10a000000 48898e58010000 48898660010000 4c898668010000 48898ef0010000 488986f8010000 4c898600020000 4d8d440007 4983e0f8 488b4220 48c7c112000000 48898e70010000 48898678010000 4c898680010000 48898e08020000 48898610020000 4c898618020000 4d8d440007 4983e0f8 4c8b4a28 4c898e20010000 48c7c100000000 48898ea0010000 48898e38020000 48898e50020000 4d85c9 7431 48c7c122000000 48898e88010000 4c898e90010000 4c898698010000 48898e38020000 4c898e40020000 4c898648020000 4f8d440807 4983e0f8 488b4230 48c7c11a000000 48898e20020000 48898628020000 4c898630020000", "e988fdffff"),
    ),
    "riscv64": (
        ("libp2p_event", "7159 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 890,
         "6d0c 10000293 f0b2ece3 1c0d0793 e38c 84aa 01053283 1057b823 03053283 1057bc23 03850293 01078513 832a c989 0002c383 00730023 0285 0305 15fd bfc5 85be 00878613 e16ee0ef 8566 1c0d0593 8626 03800793 6e14 4729 14e5bc23 16d5b023 16f5b423 1ee5b823 1ed5bc23 20f5b023 97b6 079d 9be1 7214 4749 16e5b823 16d5bc23 18f5b023 20e5b423 20d5b823 20f5bc23 97b6 079d 9be1 02863803 1305b023 4701 1ae5b023 22e5bc23 24e5b823 02080063 02200713 18e5b423 1905b823 18f5bc23 22e5bc23 2505b023 24f5b423 97c2 079d 9be1 7a14 4769 22e5b023 22d5b423 22f5b823", "bd1d"),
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
        if ([raw for _, raw, _ in listing[start:start + len(prefix)]] != prefix
                or [raw for _, raw, _ in listing[site - len(args):site]] != args
                or [raw for _, raw, _ in listing[site + 1:site + 1 + len(suffix)]] != suffix):
            raise ValueError(f"{runner}: changed partial send request or continuation in {symbol}")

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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "on-partial-send-test.o":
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
    entry = vector_address(runner, system, nm, "_test_on_partial_send" if system == "macos" else "test_on_partial_send")
    if text_bytes(runner, leaf, len(model), objdump) != model:
        raise ValueError(f"{runner}: vector executable has different {ENTRY} bytes")
    instructions = disassembly(runner, objdump, isa, f"--start-address={entry:#x}",
                               f"--stop-address={entry + 8:#x}")
    branch = BRANCH.match(instructions[0][2]) if instructions and instructions[0][0] == entry else None
    if not branch or branch[1] not in {"b", "j", "jmp", "jmpq"} or int(branch[2], 16) != leaf:
        raise ValueError(f"{runner}: direct test must tail-branch to {ENTRY}")


def check_callees(runner, isa, start, resolve, objdump, models):
    results = {}
    for key, (name, axes) in CALLEES.items():
        model = bytes(models[key + "-" + isa])
        callee = resolve(name, len(model))
        offsets, distance = axes[isa]
        origin = start
        if callee != origin + distance:
            raise ValueError(f"{runner}: {name} moved from its bound address")
        sites = [origin + offset for offset in offsets]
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
        raise ValueError("expected partial send handler and callee images for each ISA")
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
