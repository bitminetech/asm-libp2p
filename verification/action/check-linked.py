#!/usr/bin/env python3
"""Bind the reviewed leaf and the 23 incoming calls to the linked images."""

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
RPC_PARTIAL = {
    "arm64": [
        "f100009f 540006a0 f94013e0 f9400404 f9400805 8b050084 8b000084 f900f7e4 f94043e4 91017c84 927df084 f900efe4 d2800286 f900f3e6 910763e1",
        "f100001f 54000521 f940f7e4 f9401be6 f9000886 f94047e6 f9000c86"
    ],
    "x86_64": [
        "4983f800 0f84fd000000 488b7c2420 4c8b4708 4c8b4f10 4d01c8 4901f8 4c898424e8010000 4c8b842480000000 4983c05f 4983e0f8 4c898424d8010000 49c7c214000000 4c899424e0010000 488db424d8010000",
        "4883f800 0f85ba000000 4c8b8424e8010000 4c8b542430 4d895010 4c8b942488000000 4d895018"
    ],
    "riscv64": [
        "00f76733 0c070263 02013503 00853703 01053783 00f70733 00a70733 1ee13423 08013703 05f70713 ff877713 1ce13c23 01400813 1f013023 1d810593",
        "08051c63 1e813703 03013803 01073823 08813803 01073c23 08013803"
    ]
}

CALLS = {
    "arm64": (
        ("libp2p_conn_teardown", 240, 64, 728, "a9b17bfd 910003fd f9000be0 f9000fe2 f9400063 f90013e3 f9400024 f90017e4 f9400424 f9001be4"),
        ("libp2p_drain_conn", 272, 96, 192, "a9af7bfd"),
        ("libp2p_emit_gossip", 352, 96, 864, "a9aa7bfd"),
        ("libp2p_on_open_stream", 128, 72, 296, "a9b87bfd 910003fd f9000be0 f9000fe1 f90013e2"),
        ("libp2p_on_partial_peers", 608, 96, 668, "a9ba7bfd"),
        ("libp2p_on_publish", 608, 96, 1600, "a9ba7bfd"),
        ("libp2p_peer_bind", 288, 96, 1056, "a9ae7bfd"),
        ("libp2p_peer_down", 96, 48, 48, "a9ba7bfd"),
        ("libp2p_rpc_msg", 784, 96, 820, "a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10a03ff"),
        ('libp2p_rpc_partial', 496, 472, 644, 'a9a17bfd 910003fd f9000be0 f9000fe1 f90013e2 f90017e3'),
        ("libp2p_step", 112, 96, 472, "a9b97bfd"),
        ("libp2p_stream_data", 256, 96, 180, "a9b07bfd"),
        ("libp2p_stream_ms", 288, 96, 276, "a9ae7bfd"),
        ("libp2p_stream_ms", 288, 96, 1008, "a9ae7bfd"),
    ),
    "x86_64": (
        ("libp2p_conn_teardown", 248, 64, 893, "4881ecf8000000 48897c2410 4889542418 488b09 48894c2420 4c8b06 4c89442428 4c8b4608 4c89442430"),
        ("libp2p_drain_conn", 216, 32, 201, "4881ecd8000000"),
        ("libp2p_emit_gossip", 296, 32, 1129, "4881ec28010000"),
        ("libp2p_on_open_stream", 152, 88, 384, "4881ec98000000 48897c2420 4889742428 4889542430 48c7c106000000"),
        ("libp2p_on_partial_peers", 584, 32, 821, "4881ec48020000"),
        ("libp2p_on_publish", 584, 32, 1958, "4881ec48020000"),
        ("libp2p_peer_bind", 232, 32, 1381, "4881ece8000000"),
        ("libp2p_peer_down", 88, 0, 61, "4883ec58"),
        ("libp2p_rpc_msg", 632, 32, 1053, "4881ec78020000"),
        ('libp2p_rpc_partial', 504, 472, 815, '4881ecf8010000 48897c2410 4889742418 4889542420 48894c2428'),
        ("libp2p_step", 56, 32, 466, "4883ec38"),
        ("libp2p_stream_data", 200, 32, 206, "4881ecc8000000"),
        ("libp2p_stream_ms", 232, 32, 355, "4881ece8000000"),
        ("libp2p_stream_ms", 232, 32, 1267, "4881ece8000000"),
    ),
    "riscv64": (
        ("libp2p_conn_teardown", 240, 64, 716, "f1010113 00113423 00a13823 00c13c23 0006b683 02d13023 0005b703 02e13423 0085b703 02e13823"),
        ("libp2p_drain_conn", 288, 112, 150, "712d"),
        ("libp2p_emit_gossip", 368, 112, 680, "7149"),
        ("libp2p_on_open_stream", 128, 72, 296, "f8010113 00113423 00a13823 00b13c23 02c13023"),
        ("libp2p_on_partial_peers", 656, 112, 530, "d7010113"),
        ("libp2p_on_publish", 656, 112, 1110, "d7010113"),
        ("libp2p_peer_bind", 304, 112, 770, "7169"),
        ("libp2p_peer_down", 96, 0, 60, "fa010113"),
        ("libp2p_rpc_msg", 704, 112, 580, "d4010113"),
        ('libp2p_rpc_partial', 496, 472, 612, 'e1010113 00113423 00a13823 00b13c23 02c13023 02d13423'),
        ("libp2p_step", 128, 112, 352, "7119"),
        ("libp2p_stream_data", 272, 112, 154, "716d"),
        ("libp2p_stream_ms", 304, 112, 240, "7169"),
        ("libp2p_stream_ms", 304, 112, 868, "7169"),
    ),
}


PEER_DOWN = {
    "arm64": ("d2800a04 d2800105 a90317e4 f94013e0 9100c3e1",
                  "b5000280 a94207e2 f9400843 8b030042 d100e042"),
    "x86_64": ("48c7042450000000 48c744240808000000 488b7c2440 4889e6",
                  "4885c0 756e 488b542440 488b742448 48035210"),
    "riscv64": ("05000293 00513023 00800293 00513423 04013503 00010593",
                  "06051263 04013603 04813583 01063283 00560633"),
}

OPEN_STREAM = {
    "arm64": ("d2800403 f90027e3 d2800183 f9002be3 f94013e0 910123e1",
              "b5000180 f94013e4 f9400485 f9400886 8b050084 8b060084 d1008084 f9400fe1 f9400c23 f9000883 f94017e3 f9000c83"),
    "x86_64": ("48c7c120000000 48894c2458 48c7c10c000000 48894c2460 488b7c2430 488d742458",
              "4885c0 752d 4c8b442430 4d8b4808 4d8b5010 4d01c8 4d01d0 4983e820 488b742428 488b4e18 49894810 488b4c2438 49894818"),
    "riscv64": ("02000693 04d13423 00c00693 04d13823 02013503 04810593",
              "02051863 02013703 00873783 01073803 00f70733 01070733 fe070713 01813583 0185b683 00d73823 02813683 00d73c23"),
}


TEARDOWN = {
    "arm64": ('f9400483 aa0303e5 924000a5 f10000bf 540003a0 aa0303e5 927800a5 f10000bf 54000321 b2780063 f9000483 d2800405 f90023e5 d2800125 f90027e5 f9400fe0 910103e1', 'f100001f 540001c1 f9400fe3 f9400465 f9400866 8b050063 8b060063 d1008063 f9400be0 f9401be4 8b000084 f9400c85 f9000865 f94017e5 f9000c65'),
    "x86_64": ('498b4808 4989c9 4983e101 4983f900 747d 4989c9 4981e100010000 4983f900 756d 4881c900010000 49894808 49c7c120000000 4c894c2440 49c7c109000000 4c894c2448 488b7c2418 488d742440', '4883f800 7535 488b4c2418 4c8b4908 4c8b5110 4c01c9 4c01d1 4883e920 488b7c2410 4c8b442430 4901f8 4d8b4818 4c894910 4c8b4c2428 4c894918'),
    "riscv64": ('00873683 00068793 0017f793 06078663 00068793 1007f793 06079063 1006e693 00d73423 02000793 04f13023 00900793 04f13423 01813503 04010593', '02051c63 01813683 0086b783 0106b803 00f686b3 010686b3 fe068693 01013503 03013703 00a70733 01873783 00f6b823 02813783 00f6bc23'),
}


def caller_edge(runner, target, isa, leaf, length, nm, listing):
    indices = {address: index for index, (address, _, _) in enumerate(listing)}
    expected = {}
    for symbol, frame, slot, offset, prologue in CALLS[isa]:
        if symbol == "libp2p_rpc_partial":
            setup, continuation = RPC_PARTIAL[isa]
        elif symbol == "libp2p_peer_down":
            setup, continuation = PEER_DOWN[isa]
        elif symbol == "libp2p_conn_teardown":
            setup, continuation = TEARDOWN[isa]
        elif symbol == "libp2p_on_open_stream":
            setup, continuation = OPEN_STREAM[isa]
        else:
            setup, continuation = ADAPTERS[isa][slot]
        if symbol == "libp2p_step" and target.startswith("macos-"):
            symbol = "_" + symbol
        caller = linked_address(runner, target, 1, nm, symbol)
        entry = indices[caller] + (6 if isa == "x86_64" and symbol not in ("libp2p_rpc_partial", "libp2p_on_open_stream", "libp2p_peer_down", "libp2p_conn_teardown") else 0)
        needed = 16
        if [r[1] for r in listing[entry:entry + len(prologue.split())]] != prologue.split() or slot % 8 != 0 or slot + needed > frame:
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
