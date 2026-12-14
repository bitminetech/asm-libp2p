#!/usr/bin/env python3
"""Bind the reviewed leaf and the 26 incoming calls to the linked images."""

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
ENTRY = "libp2p_action"
BRANCH = re.compile(r"^(callq?|bl|jal|j|jmpq?|b) (?:ra, )?(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 24, "x86_64": 24, "riscv64": 23}

# Exact private request stores, argument setup and result recovery for each
# caller slot. The partial RPC keeps six live fields below its request.
ADAPTERS = {
    "arm64": {
        96: ("a90603e1 f9400780 910183e1",
              "b5000100 f9400780 f9400809 f94033ea cb0a0129 91006000 8b090000 14000002 d2800000"),
        144: ("a90903e1 f9400780 910243e1",
              "b5000100 f9400780 f9400809 f9404bea cb0a0129 91006000 8b090000 14000002 d2800000"),
    },
    "x86_64": {
        32: ("4889742420 48897c2428 498b7e08 488d742420",
              "4885c0 7514 498b4608 488b4810 482b4c2420 488d440818 eb02 31c0"),
        80: ("4889742450 48897c2458 498b7e08 488d742450",
              "4885c0 7514 498b4608 488b4810 482b4c2450 488d440818 eb02 31c0"),
    },
    "riscv64": {
        112: ("f8ae fcaa 008d3503 188c",
              "e919 008d3503 01053283 7346 406282b3 0561 9516 a011 4501"),
        160: ("f12e f52a 008d3503 110c",
              "e919 008d3503 01053283 730a 406282b3 0561 9516 a011 4501"),
    },
}

# Owner, allocated frame bytes, request slot, direct call offset, allocation.
CALLS = {
    "arm64": (
        ("libp2p_conn_send_close", 112, 96, 76, "a9b97bfd"),
        ("libp2p_conn_teardown", 128, 96, 316, "a9b87bfd"),
        ("libp2p_drain_conn", 272, 96, 192, "a9af7bfd"),
        ("libp2p_emit_gossip", 352, 96, 624, "a9aa7bfd"),
        ("libp2p_on_accepted", 256, 96, 64, "a9b07bfd"),
        ("libp2p_on_accepted", 256, 96, 296, "a9b07bfd"),
        ("libp2p_on_dial", 256, 96, 72, "a9b07bfd"),
        ("libp2p_on_dial", 256, 96, 496, "a9b07bfd"),
        ("libp2p_on_open_stream", 272, 96, 448, "a9af7bfd"),
        ("libp2p_on_partial_peers", 336, 96, 372, "a9ab7bfd"),
        ("libp2p_on_publish", 304, 96, 712, "a9ad7bfd"),
        ("libp2p_peer_bind", 288, 96, 900, "a9ae7bfd"),
        ("libp2p_peer_down", 288, 96, 56, "a9ae7bfd"),
        ("libp2p_peer_topic", 320, 96, 68, "a9ac7bfd"),
        ("libp2p_pend_status", 128, 96, 56, "a9b87bfd"),
        ("libp2p_q_send", 256, 96, 52, "a9b07bfd"),
        ("libp2p_rpc_msg", 352, 96, 600, "a9aa7bfd"),
        ("libp2p_rpc_partial", 384, 144, 404, "a9a87bfd"),
        ("libp2p_step", 112, 96, 468, "a9b97bfd"),
        ("libp2p_stream_abort", 112, 96, 80, "a9b97bfd"),
        ("libp2p_stream_data", 256, 96, 164, "a9b07bfd"),
        ("libp2p_stream_failed", 112, 96, 56, "a9b97bfd"),
        ("libp2p_stream_kill", 112, 96, 92, "a9b97bfd"),
        ("libp2p_stream_ms", 144, 96, 192, "a9b77bfd"),
        ("libp2p_stream_ms", 144, 96, 736, "a9b77bfd"),
        ("libp2p_stream_remote_fin", 112, 96, 104, "a9b97bfd"),
    ),
    "x86_64": (
        ("libp2p_conn_send_close", 56, 32, 66, "4883ec38"),
        ("libp2p_conn_teardown", 56, 32, 335, "4883ec38"),
        ("libp2p_drain_conn", 216, 32, 201, "4881ecd8000000"),
        ("libp2p_emit_gossip", 296, 32, 815, "4881ec28010000"),
        ("libp2p_on_accepted", 200, 32, 61, "4881ecc8000000"),
        ("libp2p_on_accepted", 200, 32, 342, "4881ecc8000000"),
        ("libp2p_on_dial", 200, 32, 70, "4881ecc8000000"),
        ("libp2p_on_dial", 200, 32, 585, "4881ecc8000000"),
        ("libp2p_on_open_stream", 216, 32, 487, "4881ecd8000000"),
        ("libp2p_on_partial_peers", 280, 32, 473, "4881ec18010000"),
        ("libp2p_on_publish", 248, 32, 865, "4881ecf8000000"),
        ("libp2p_peer_bind", 232, 32, 1168, "4881ece8000000"),
        ("libp2p_peer_down", 232, 32, 54, "4881ece8000000"),
        ("libp2p_peer_topic", 264, 32, 62, "4881ec08010000"),
        ("libp2p_pend_status", 72, 32, 49, "4883ec48"),
        ("libp2p_q_send", 200, 32, 47, "4881ecc8000000"),
        ("libp2p_rpc_msg", 296, 32, 750, "4881ec28010000"),
        ("libp2p_rpc_partial", 328, 80, 555, "4881ec48010000"),
        ("libp2p_step", 56, 32, 462, "4883ec38"),
        ("libp2p_stream_abort", 56, 32, 75, "4883ec38"),
        ("libp2p_stream_data", 200, 32, 170, "4881ecc8000000"),
        ("libp2p_stream_failed", 56, 32, 49, "4883ec38"),
        ("libp2p_stream_kill", 56, 32, 98, "4883ec38"),
        ("libp2p_stream_ms", 88, 32, 244, "4883ec58"),
        ("libp2p_stream_ms", 88, 32, 929, "4883ec58"),
        ("libp2p_stream_remote_fin", 56, 32, 106, "4883ec38"),
    ),
    "riscv64": (
        ("libp2p_conn_send_close", 128, 112, 66, "7119"),
        ("libp2p_conn_teardown", 144, 112, 280, "7175"),
        ("libp2p_drain_conn", 288, 112, 150, "712d"),
        ("libp2p_emit_gossip", 368, 112, 498, "7149"),
        ("libp2p_on_accepted", 272, 112, 52, "716d"),
        ("libp2p_on_accepted", 272, 112, 194, "716d"),
        ("libp2p_on_dial", 272, 112, 60, "716d"),
        ("libp2p_on_dial", 272, 112, 326, "716d"),
        ("libp2p_on_open_stream", 288, 112, 288, "712d"),
        ("libp2p_on_partial_peers", 352, 112, 292, "710d"),
        ("libp2p_on_publish", 320, 112, 480, "7129"),
        ("libp2p_peer_bind", 304, 112, 662, "7169"),
        ("libp2p_peer_down", 304, 112, 50, "7169"),
        ("libp2p_peer_topic", 336, 112, 56, "714d"),
        ("libp2p_pend_status", 144, 112, 48, "7175"),
        ("libp2p_q_send", 272, 112, 44, "716d"),
        ("libp2p_rpc_msg", 368, 112, 398, "7149"),
        ("libp2p_rpc_partial", 400, 160, 292, "7165"),
        ("libp2p_step", 128, 112, 348, "7119"),
        ("libp2p_stream_abort", 128, 112, 68, "7119"),
        ("libp2p_stream_data", 272, 112, 132, "716d"),
        ("libp2p_stream_failed", 128, 112, 48, "7119"),
        ("libp2p_stream_kill", 128, 112, 80, "7119"),
        ("libp2p_stream_ms", 160, 112, 172, "7135"),
        ("libp2p_stream_ms", 160, 112, 624, "7135"),
        ("libp2p_stream_remote_fin", 128, 112, 94, "7119"),
    ),
}


def caller_edge(runner, target, isa, leaf, length, nm, listing):
    indices = {address: index for index, (address, _, _) in enumerate(listing)}
    expected = {}
    for symbol, frame, slot, offset, prologue in CALLS[isa]:
        setup, continuation = ADAPTERS[isa][slot]
        if symbol == "libp2p_step" and target.startswith("macos-"):
            symbol = "_" + symbol
        caller = linked_address(runner, target, 1, nm, symbol)
        entry = indices[caller] + (6 if isa == "x86_64" else 0)
        needed = 16
        if listing[entry][1] != prologue or slot % 8 != 0 or slot + needed > frame:
            raise ValueError(f"{runner}: changed local frame of {symbol}")
        expected[caller + offset] = (symbol, frame, slot, offset, setup.split(), continuation.split())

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
        symbol, frame, slot, offset, setup, continuation = expected.pop(address)
        before = [row[1] for row in listing[index - len(setup):index]]
        after = [row[1] for row in listing[index + 1:index + 1 + len(continuation)]]
        if before != setup or after != continuation:
            raise ValueError(f"{runner}: changed {symbol} arguments or result consumption")
        edges.append({"caller": symbol, "offset": offset, "frame": frame,
                      "request_offset": slot,
                      "setup": setup, "continuation": continuation})
    if expected:
        raise ValueError(f"{runner}: missing the original calls to {ENTRY}")
    return edges


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "action-test.o":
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
    entry = vector_address(runner, system, nm, "_test_action" if system == "macos" else "test_action")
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
    if set(images) != set(CALLS):
        raise ValueError("expected three independently pinned images")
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
        "calls": caller_edge(runner, args.target, isa, leaf, len(image), args.nm, listing),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
