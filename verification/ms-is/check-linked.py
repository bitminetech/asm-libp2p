#!/usr/bin/env python3
"""Verify the linked negotiation comparison, its nested comparators and caller ABI."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[2]
WAKE = runpy.run_path(str(ROOT / "tests/verify/wake_at_linked_image.py"))
GS = runpy.run_path(str(ROOT / "verification/gs-proposal/check-linked.py"))
COMPARE = runpy.run_path(str(ROOT / "verification/byte-comparison/check-linked.py"))
WRAPPER, CALLEE, LEAF = "libp2p_ms_is", "libp2p_compare", "libp2p_equal"
BRIDGE = "test_ms_is"
CALL_SITE = {"x86_64": 82, "arm64": 64, "riscv64": 56}
# The recorded windows cover the record argument, literal or stack source,
# length word, aligned result pointer, and the result reload. Relative calls
# themselves are signed-decoded against the linked symbols.
CALLERS = {
    "x86_64": {
        "libp2p_conn_ms": {
            "frame": "53 55 4154 4155 4156 4157 4883ec28",
            0x043: "488dbbe0040000 488d35b8e8ffff 48c744241013000000 488d542410 488d4c2418 488b442418",
            0x0c0: "488dbbe0040000 488d355be8ffff 48c744241007000000 488d542410 488d4c2418 488b442418",
            0x11d: "488dbbe0040000 488d3506e8ffff 48c74424100d000000 488d542410 488d4c2418 488b442418",
            0x16b: "488dbbe0040000 488d35c8e7ffff 48c74424100d000000 488d542410 488d4c2418 488b442418",
            0x200: "488dbbe0040000 488d351be7ffff 48c744241007000000 488d542410 488d4c2418 488b442418",
            0x248: "480f45f0 488dbbe0040000 48c74424100d000000 488d542410 488d4c2418 488b442418",
            0x2ac: "488dbbe0040000 488d3567e6ffff 48c744241003000000 488d542410 488d4c2418 488b442418",
        },
        "libp2p_stream_is_proposal": {
            "frame": "53 55 4154 4155 4156 4157 4883ec58",
            0x054: "488d742428 488dbb80000000 48c74424380f000000 488d542438 488d4c2440 488b442440",
        },
        "libp2p_stream_ms": {
            "frame": "53 55 4154 4155 4156 4157 4883ec58",
            0x03f: "488dbb80000000 488d35fcd0ffff 48c744243013000000 488d542430 488d4c2438 488b442438",
            0x157: "488dbb80000000 488d35fccfffff 48c744243003000000 488d542430 488d4c2438 488b442438",
            0x1b6: "488dbb80000000 488d35cdcfffff 48c74424300f000000 488d542430 488d4c2438 488b442438",
            0x1ff: "488dbb80000000 488d356cf8ffff 48c74424300f000000 488d542430 488d4c2438 488b442438",
            0x240: "488dbb80000000 488d353bf8ffff 48c74424300f000000 488d542430 488d4c2438 488b442438",
            0x2b7: "488dbb80000000 488d35dcceffff 48c74424300f000000 488d542430 488d4c2438 488b442438",
        },
    },
    "arm64": {
        "libp2p_conn_ms": {
            "frame": "a9b97bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb",
            0x048: "91138260 10ff4621 d2800269 f90033e9 910183e2 9101a3e3 f94037e0",
            0x0a8: "91138260 10ff4421 d28000e9 f90033e9 910183e2 9101a3e3 f94037e0",
            0x0ec: "91138260 10ff4241 d28001a9 f90033e9 910183e2 9101a3e3 f94037e0",
            0x124: "91138260 10ff4101 d28001a9 f90033e9 910183e2 9101a3e3 f94037e0",
            0x194: "91138260 10ff3cc1 d28000e9 f90033e9 910183e2 9101a3e3 f94037e0",
            0x1cc: "91138260 aa1703e1 d28001a9 f90033e9 910183e2 9101a3e3 f94037e0",
            0x218: "91138260 10ff3861 d2800069 f90033e9 910183e2 9101a3e3 f94037e0",
        },
        "libp2p_stream_is_proposal": {
            "frame": "a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb",
            0x050: "910183e1 91020260 d28001e9 f9003be9 9101c3e2 9101e3e3 f9403fe0",
        },
        "libp2p_stream_ms": {
            "frame": "a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb",
            0x044: "91020260 10fe85c1 d2800269 f90033e9 910183e2 9101a3e3 f94037e0",
            0x118: "91020260 10fe7fe1 d2800069 f90033e9 910183e2 9101a3e3 f94037e0",
            0x160: "91020260 10fe7f21 d28001e9 f90033e9 910183e2 9101a3e3 f94037e0",
            0x190: "91020260 10ffc6e1 d28001e9 f90033e9 910183e2 9101a3e3 f94037e0",
            0x1c0: "91020260 10ffc5e1 d28001e9 f90033e9 910183e2 9101a3e3 f94037e0",
            0x21c: "91020260 10fe79c1 d28001e9 f90033e9 910183e2 9101a3e3 f94037e0",
        },
    },
    "riscv64": {
        "libp2p_conn_ms": {
            "frame": "7119 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee",
            0x042: "4e048513 fffff597 e3658593 42cd f896 1890 18b4 7566",
            0x098: "4e048513 fffff597 e0058593 429d f896 1890 18b4 7566",
            0x0d4: "4e048513 fffff597 dcc58593 42b5 f896 1890 18b4 7566",
            0x106: "4e048513 fffff597 daa58593 42b5 f896 1890 18b4 7566",
            0x162: "4e048513 fffff597 d3658593 429d f896 1890 18b4 7566",
            0x192: "d24a8a93 4e048513 85d6 42b5 f896 1890 18b4 7566",
            0x1ce: "4e048513 fffff597 cc258593 428d f896 1890 18b4 7566",
        },
        "libp2p_stream_is_proposal": {
            "frame": "7135 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee",
            0x042: "188c 08048513 42bd e116 0110 0134 652a",
        },
        "libp2p_stream_ms": {
            "frame": "7135 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee",
            0x03e: "08048513 ffffe597 a7a58593 42cd f896 1890 18b4 7566",
            0x0f0: "08048513 ffffe597 9e058593 428d f896 1890 18b4 7566",
            0x136: "08048513 ffffe597 9ca58593 42bd f896 1890 18b4 7566",
            0x162: "08048513 00000597 a2e58593 42bd f896 1890 18b4 7566",
            0x18e: "08048513 00000597 a1258593 42bd f896 1890 18b4 7566",
            0x1d6: "08048513 ffffe597 93a58593 42bd f896 1890 18b4 7566",
        },
    },
}


HEADER = b"/multistream/1.0.0\n"
NOISE = b"/noise\n"
YAMUX = b"/yamux/1.0.0\n"
MPLEX = b"/mplex/6.7.0\n"
NO_PROTOCOL = b"na\n"
LITERALS = {
    "libp2p_conn_ms": [HEADER, NOISE, YAMUX, MPLEX, NOISE, (YAMUX, MPLEX), NO_PROTOCOL],
    "libp2p_stream_ms": [HEADER, NO_PROTOCOL, b"/meshsub/1.1.0\n", b"/meshsub/1.2.0\n",
                         b"/meshsub/1.3.0\n", b"/ipfs/id/1.0.0\n"],
    "libp2p_stream_is_proposal": [None],
}


def signed(word, width):
    return (word ^ (1 << (width - 1))) - (1 << (width - 1))


def literal_address(isa, rows, reg):
    pc, raw, _ = rows[0]
    if isa == "x86_64":
        data = bytes.fromhex(raw)
        if len(data) != 7 or data[:3] != bytes([0x48, 0x8D, 0x05 | (reg << 3)]):
            raise ValueError("expected a RIP-relative negotiation literal")
        return pc + 7 + int.from_bytes(data[3:], "little", signed=True)
    word = int(raw, 16)
    if isa == "arm64":
        if word & 0x9F00001F != 0x10000000 | reg:
            raise ValueError("expected an ADR negotiation literal")
        imm = ((word >> 5) & 0x7FFFF) << 2 | ((word >> 29) & 3)
        return pc + signed(imm, 21)
    add_pc, add_raw, _ = rows[1]
    add = int(add_raw, 16)
    if (len(raw) != 8 or len(add_raw) != 8 or add_pc != pc + 4
            or word & 0xFFF != (reg << 7) | 0x17
            or add & 0xFFFFF != (reg << 15) | (reg << 7) | 0x13):
        raise ValueError("expected an AUIPC/ADDI negotiation literal")
    return pc + signed(word & 0xFFFFF000, 32) + signed(add >> 20, 12)


def check_literal(args, binary, isa, listing, index, expected):
    if expected is None:
        return
    reg = {"x86_64": 6, "arm64": 1, "riscv64": 11}[isa]
    back = {"x86_64": 4, "arm64": 5, "riscv64": 6}[isa]
    if isinstance(expected, bytes):
        addresses = [literal_address(isa, listing[index - back:], reg)]
        expected = (expected,)
    elif isa == "x86_64":
        choose = [row[1] for row in listing[index - 6:index - 4]]
        if choose != ["48f7c580000000", "480f45f0"]:
            raise ValueError("changed multiplexing literal selection")
        addresses = [literal_address(isa, listing[index - 8:], reg),
                     literal_address(isa, listing[index - 7:], 0)]
    elif isa == "arm64":
        if listing[index - 10][1] != "f279029f" or listing[index - 7][1] != "9a971137":
            raise ValueError("changed multiplexing literal selection")
        addresses = [literal_address(isa, listing[index - 9:], 23),
                     literal_address(isa, listing[index - 8:], 9)]
    else:
        if listing[index - 12][1] != "08097293" or listing[index - 9][1] != "00028663":
            raise ValueError("changed multiplexing literal selection")
        addresses = [literal_address(isa, listing[index - 11:], 21),
                     literal_address(isa, listing[index - 8:], 21)]
    for addr, expected_bytes in zip(addresses, expected, strict=True):
        if addr % 8 or WAKE["text_bytes"](binary, addr, len(expected_bytes), args.objdump) != expected_bytes:
            raise ValueError(f"{binary}: unaligned or changed negotiation literal at {addr:#x}")


def address(args, binary, symbol, size=1, vector=False):
    if not (vector and args.target.startswith("macos-")):
        return WAKE["linked_address"](binary, args.target, size, args.nm, symbol)
    import re

    link_map = binary.with_suffix(".map").read_text()
    objects = {int(idx): name for idx, name in re.findall(r"^\[\s*(\d+)\]\s+(.+)$", link_map, re.M)}
    matches = re.findall(
        rf"^0x([0-9a-fA-F]+)\s+0x([0-9a-fA-F]+)\s+\[\s*(\d+)\]\s+_?{symbol}$", link_map, re.M)
    if len(matches) != 1:
        raise ValueError(f"{binary}: expected one vector map symbol {symbol}")
    start, extent, owner = (int(value, radix) for value, radix in zip(matches[0], (16, 16, 10)))
    if extent < size or Path(objects.get(owner, "")).name != "ms-is-test.o":
        raise ValueError(f"{binary}: wrong vector symbol extent or object for {symbol}")
    return start


def check(args, binary, models, vector=False):
    isa = args.target.split("-", 1)[1]
    images = {symbol: bytes(model[isa]) for symbol, model in models.items()}
    starts = {name: address(args, binary, name, len(image), vector)
              for name, image in images.items()}
    ranges = sorted((starts[name], starts[name] + len(code)) for name, code in images.items())
    if any(end > start for (_, end), (start, _) in zip(ranges, ranges[1:])):
        raise ValueError(f"{binary}: the linked proof images overlap")
    for name, image in images.items():
        if WAKE["text_bytes"](binary, starts[name], len(image), args.objdump) != image:
            raise ValueError(f"{binary}: {name} differs from the reviewed image")

    listing = WAKE["disassembly"](binary, args.objdump, isa)
    indices = {pc: i for i, (pc, _, _) in enumerate(listing)}
    compare_call = listing[indices[starts[WRAPPER] + CALL_SITE[isa]]]
    GS["check_call"](compare_call, isa, starts[CALLEE])
    if COMPARE["call_target"](isa, starts[CALLEE], images[CALLEE]) != starts[LEAF]:
        raise ValueError(f"{binary}: the comparator does not call the reviewed byte equality")

    live = set()
    for owner, checks in CALLERS[isa].items():
        begin = address(args, binary, owner, vector=vector)
        index = indices[begin]
        frame = checks["frame"].split()
        if [row[1] for row in listing[index:index + len(frame)]] != frame:
            raise ValueError(f"{binary}: {owner} has a different frame")
        call_sites = ((offset, expected) for offset, expected in checks.items() if offset != "frame")
        for (offset, expected), literal in zip(call_sites, LITERALS[owner], strict=True):
            site = begin + offset
            index = indices[site]
            before, after = expected.split()[:-1], expected.split()[-1]
            actual = [row[1] for row in listing[index - len(before):index]]
            if actual != before or listing[index + 1][1] != after:
                raise ValueError(f"{binary}: changed aligned arguments or result at {owner}+{offset:#x}")
            GS["check_call"](listing[index], isa, starts[WRAPPER])
            check_literal(args, binary, isa, listing, index, literal)
            live.add(site)

    observed = {pc for pc, _, op in listing
                if (match := GS["EDGE"].match(op)) and int(match[1], 16) == starts[WRAPPER]}
    if vector:
        bridge = address(args, binary, BRIDGE, vector=True)
        live.add(bridge)
        if listing[indices[bridge]][2].split()[0] not in {"b", "j", "jmp", "jmpq"}:
            raise ValueError(f"{binary}: the vector bridge must tail-call the actual helper")
    if observed != live:
        raise ValueError(f"{binary}: unexpected linked negotiation edge set {sorted(observed ^ live)}")
    return {"runner_sha256": hashlib.sha256(binary.read_bytes()).hexdigest(),
            "images_sha256": {name: hashlib.sha256(code).hexdigest() for name, code in images.items()},
            "caller_count": 14}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=WAKE["TARGETS"])
    parser.add_argument("--runner", required=True, type=Path)
    parser.add_argument("--vectors", required=True, type=Path)
    parser.add_argument("--model", required=True, type=Path)
    parser.add_argument("--compare-model", required=True, type=Path)
    parser.add_argument("--leaf-model", required=True, type=Path)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    models = {name: json.loads(path.read_text()) for name, path in
              zip((WRAPPER, CALLEE, LEAF), (args.model, args.compare_model, args.leaf_model))}
    print(json.dumps({"target": args.target, "ordinary": check(args, args.runner, models),
                      "vectors": check(args, args.vectors, models, True)}, sort_keys=True))


if __name__ == "__main__":
    main()
