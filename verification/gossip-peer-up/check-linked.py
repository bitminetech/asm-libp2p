#!/usr/bin/env python3
"""Check the linked GossipSub peer handler, both callers and all callee images."""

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
ENTRY = "libp2p_gossip_peer_up"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 65, "x86_64": 65, "riscv64": 66}
CALLEES = {
    "dw_ring": ("libp2p_dw_ring", {
        "arm64": ([60], -3840),
        "x86_64": ([75], -3728),
        "riscv64": ([60], -2880),
    }),
    "zero": ("libp2p_zero", {
        "arm64": ([108], -55696),
        "x86_64": ([138], -56992),
        "riscv64": ([108], -42016),
    }),
    "stream_open": ("libp2p_stream_open", {
        "arm64": ([200], 49568),
        "x86_64": ([257], 54800),
        "riscv64": ([200], 38720),
    }),
    "stream_index": ("libp2p_stream_index", {
        "arm64": ([224], -22880),
        "x86_64": ([287], -23248),
        "riscv64": ([224], -18352),
    }),
}

CALLS = {
    "arm64": (
        ("libp2p_conn_teardown", "a9b17bfd 910003fd f9000be0 f9000fe2 f9400063 f90013e3 f9400024 f90017e4 f9400424 f9001be4", 572,
         "f9402be3 f100007f 540003a0 f9400be0 f9401fe4 f9428805 aa0303e6 cb0500c6 d283f645 f2b63f65 f2c00025 9b057cc6 d36590c6 d360fcc6 f9000486 8b000063 f9400465 924000a5 f9402486 927ff8c6 aa0500c6 f9002486 f9401865 f9003085 f9401c65 f9003485 f9401065 f9003885 910103e1", "14000036 f9400be0"),
        ("libp2p_peer_bind", "a9ae7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 1500,
         "f9400a69 f90033e9 aa1b03e0 910183e1", '14000033 f240013f'),
    ),
    "x86_64": (
        ("libp2p_conn_teardown", "4881ecf8000000 48897c2410 4889542418 488b09 48894c2420 4c8b06 4c89442428 4c8b4608 4c89442430", 705,
         "488b4c2450 4883f900 7472 488b7c2410 4c8b442438 4c8b8f10050000 4989ca 4d29ca 49b9b21ffbb101000000 4d0fafd1 49c1e21b 49c1ea20 4d895008 4801f9 4c8b4908 4983e101 4d8b5048 4983e2fe 4d09ca 4d895048 4c8b4930 4d894860 4c8b4938 4d894868 4c8b4920 4d894870 488d742440", "e9f2000000 488b7c2410"),
        ("libp2p_peer_bind", "53 55 4154 4155 4156 4157 4881ece8000000", 1955,
         "488b4310 4889442420 4c89ff 488d742420", 'e9d8000000 48f7430801000000'),
    ),
    "riscv64": (
        ("libp2p_conn_teardown", "f1010113 00113423 00a13823 00c13c23 0006b683 02d13023 0005b703 02e13423 0085b703 02e13823", 568,
         "05013683 06068c63 01013503 03813703 51053783 00068813 40f80833 000d97b7 fd978793 00d79793 fb278793 02f80833 01b81813 02085813 01073423 00a686b3 0086b783 0017f793 04873803 ffe87813 00f86833 05073423 0306b783 06f73023 0386b783 06f73423 0206b783 06f73823 04010593", "0cc0006f 01013503"),
        ("libp2p_peer_bind", "7169 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea", 1056,
         "0104b283 f896 8566 188c", 'a045 0084b283'),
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
            raise ValueError(f"{runner}: changed GossipSub peer request or continuation in {symbol}")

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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "gossip-peer-up-test.o":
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
    entry = vector_address(runner, system, nm, "_test_gossip_peer_up" if system == "macos" else "test_gossip_peer_up")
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
        raise ValueError("expected GossipSub peer handler and callee images for each ISA")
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
