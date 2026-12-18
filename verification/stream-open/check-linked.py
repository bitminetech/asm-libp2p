#!/usr/bin/env python3
"""Check the linked outbound stream handler, both callers and all callee images."""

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
ENTRY = "libp2p_stream_open"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 111, "x86_64": 113, "riscv64": 112}
HEADER = {'arm64': -80792, 'x86_64': -86456, 'riscv64': -63704}
CALLEES = {
    "stream_new": ("libp2p_stream_new", {
        "arm64": ([96], -72256),
        "x86_64": ([120], -77872),
        "riscv64": ([96], -52336),
    }),
    "stream_ms_out": ("libp2p_stream_ms_out", {
        "arm64": ([180], -70608),
        "x86_64": ([233], -76256),
        "riscv64": ([184], -55712),
    }),
    "stream_propose": ("libp2p_stream_propose", {
        "arm64": ([196], -71056),
        "x86_64": ([253], -75728),
        "riscv64": ([200], -55984),
    }),
    "stream_free": ("libp2p_stream_free", {
        "arm64": ([396], -912),
        "x86_64": ([529], -928),
        "riscv64": ([396], -880),
    }),
    "heap_free": ("libp2p_heap_free", {
        "arm64": ([416], -104592),
        "x86_64": ([550], -111232),
        "riscv64": ([416], -80192),
    }),
}

CALLS = {
    "arm64": (
        ("libp2p_gossip_peer_up", "a9b97bfd 910003fd f9000be0 f9000fe1", 200,
         "f9400be0 f94013e4 8b000084 f9400485 d280d206 9b067ca5 f9428804 8b050084 f9001be4 d2800043 f9001fe3 d2800003 f90023e3 f90027e3 f9424404 f9425c05 8b050084 d2800023 8b030084 f9002be4 9100c3e1 910163e2", "f9402fe3 b4000143"),
        ("libp2p_on_open_stream", "a9af7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 468,
         "f9406fe7 f94073e8 f94077e9 f9407bea aa1403e0 d2800061 f9400e62 aa1703e3 aa1603e4 cb1b0000 a90607e0 a9070fe2 f90043e4 aa1b03e0 910183e1 910223e2", "f94047e0 b5000280 d2800180"),
    ),
    "x86_64": (
        ("libp2p_gossip_peer_up", "4881ec88000000 48897c2420 4889742428", 257,
         "488b7c2420 4c8b442430 4901f8 4d8b4808 49c7c290060000 4d0fafca 4c8b8710050000 4d01c8 4c89442440 48c7c102000000 48894c2448 48c7c100000000 48894c2450 48894c2458 4c8b8788040000 4c8b8fb8040000 4d01c8 48c7c101000000 4901c8 4c89442460 488d742440 488d542468", "488b4c2468 4885c9 742a"),
        ("libp2p_on_open_stream", "53 55 4154 4155 4156 4157 4881ecd8000000", 512,
         "4c8b8c2490000000 4c8b942498000000 4c8b9c24a0000000 31c9 4889f8 4889ef be03000000 488b5318 488b0c24 4d89e8 4c29ff 48897c2420 4889742428 4889542430 48894c2438 4c89442440 4c89ff 488d742420 488d542448", "488b442448 4885c0 754e"),
    ),
    "riscv64": (
        ("libp2p_gossip_peer_up", "f9010113 00113423 00a13823 00b13c23", 200,
         "01013503 02013703 00a70733 00873783 69000813 030787b3 51053703 00f70733 02e13823 00200693 02d13c23 00000693 04d13023 04d13423 48853703 4b853783 00f70733 00100693 00d70733 04e13823 03010593 05810613", "05813683 02068463"),
        ("libp2p_on_open_stream", "712d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea", 298,
         "4601 6e4e 6eee 7f0e 7fae 854a 458d 6c90 86d6 8752 41950533 f8aa fcae e132 e536 e93a 8566 188c 0930", "656a ed15 4531"),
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
            raise ValueError(f"{runner}: changed outbound stream request or continuation in {symbol}")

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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "stream-open-test.o":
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
    entry = vector_address(runner, system, nm, "_test_stream_open" if system == "macos" else "test_stream_open")
    if text_bytes(runner, leaf, len(model), objdump) != model:
        raise ValueError(f"{runner}: vector executable has different {ENTRY} bytes")
    instructions = disassembly(runner, objdump, isa, f"--start-address={entry:#x}",
                               f"--stop-address={entry + 8:#x}")
    branch = BRANCH.match(instructions[0][2]) if instructions and instructions[0][0] == entry else None
    if not branch or branch[1] not in {"b", "j", "jmp", "jmpq"} or int(branch[2], 16) != leaf:
        raise ValueError(f"{runner}: direct test must tail-branch to {ENTRY}")


def check_callees(runner, isa, start, resolve, objdump, models):
    header = b"/multistream/1.0.0\n"
    if text_bytes(runner, start + HEADER[isa], len(header), objdump) != header:
        raise ValueError(f"{runner}: wrong multistream header at the PC-relative source")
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
        raise ValueError("expected outbound stream handler and callee images for each ISA")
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
