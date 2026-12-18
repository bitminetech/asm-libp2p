#!/usr/bin/env python3
"""Check the exact Noise output reservation image and its four linked callers."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy

shared = runpy.run_path(str(Path(__file__).with_name("wake_at_linked_image.py")))
TARGETS = shared["TARGETS"]
ENTRY = "libp2p_noise_out"
BEGIN = "libp2p_noise_begin"
MESSAGE = "libp2p_noise_message"
CONN = "libp2p_conn_out"
WRAPPER = "test_libp2p_noise_out"
JUMP = re.compile(r"^(?:jmpq?|b|j|jal) (?:zero, )?(0x[0-9a-f]+)(?: |$)")
CALL = re.compile(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?: |$)")

# Caller-relative call and shortage destinations, setup bytes and consuming reload.
CALLS = {
    "arm64": (
        (BEGIN, 0xE0, 0x2A8, "aa1303e0 d2800441 f90033e1 910183e1 9101a3e2", "b5000e20 f94037f4 8b140274 91028294"),
        (MESSAGE, 0x1C4, 0x8F0, "91018ac1 aa1303e0 f90033e1 910183e1 9101a3e2", "b5003940 f94037f7 8b170277 910282f7"),
        (MESSAGE, 0x874, 0x8F0, "91010ac1 aa1303e0 f90033e1 910183e1 9101a3e2", "b50003c0 f94037f7 8b170277 910282f7"),
        (CONN, 0x24, 0x60, "f9400be0 910083e1 910063e2", "b50001c0 f9400be4 f9400fe5 91028084 8b050085"),
    ),
    "riscv64": (
        (BEGIN, 0xDE, 0x216, "8526 02200593 f8ae 188c 18b0", "12051a63 7966 9926 0a090913"),
        (MESSAGE, 0x136, 0x5F6, "062a0593 8526 f8ae 188c 18b0", "4a051e63 7ae6 9aa6 0a0a8a93"),
        (MESSAGE, 0x596, 0x5F6, "042a0593 8526 f8ae 188c 18b0", "ed31 7ae6 9aa6 0a0a8a93"),
        (CONN, 0x24, 0x64, "01013503 02010593 01810613", "02051e63 01013703 01813783 0a070713 00f707b3"),
    ),
    "x86_64": (
        (BEGIN, 0x118, 0x2E1, "4889df be22000000 4889742428 488d742428 488d542430", "4885c0 0f85bb010000 488b442430 488dac03a0000000"),
        (MESSAGE, 0x1D9, 0xA0E, "498d7562 4889df 4889742428 488d742428 488d542430", "4885c0 0f8527080000 488b442430 488d8403a0000000 48890424"),
        (MESSAGE, 0x975, 0xA0E, "498d7542 4889df 4889742428 488d742428 488d542430", "4885c0 0f858b000000 488b442430 488d8403a0000000 48890424"),
        (CONN, 0x26, 0x66, "488b3c24 488d742410 488d542408", "4885c0 7536 4c8b0c24 4c8b442408 4981c1a0000000 4d01c1"),
    ),
}


# Each reservation operates with two aligned eight-byte words in its owner's live frame.
FRAME = {
    "arm64": {
        BEGIN: (256, 96, 104, "a9b07bfd", 0x2A8, "a8d07bfd"),
        MESSAGE: (320, 96, 104, "a9ac7bfd", 0x8FC, "a8d47bfd"),
        CONN: (176, 32, 24, "a9b57bfd 910003fd f9000be0 aa0203e0 910083e2", 0x60, "a8cb7bfd d65f03c0"),
    },
    "riscv64": {
        BEGIN: (272, 112, 120, "716d", 0x216, "6151"),
        MESSAGE: (336, 112, 120, "714d", 0x5FC, "6171"),
        CONN: (176, 32, 24, "f5010113 00113023 00a13823 00060513 02010613", 0x64, "00013083 0b010113 00008067"),
    },
    "x86_64": {
        BEGIN: (200, 40, 48, "4881ecc8000000", 0x2E1, "4881c4c8000000"),
        MESSAGE: (264, 40, 48, "4881ec08010000", 0xA1A, "4881c408010000"),
        CONN: (168, 16, 8, "4881eca8000000 48893c24 4889d7 488d542410", 0x66, "4881c4a8000000 c3"),
    },
}


def check_frame(isa, name, start, listing, at):
    frame, request, output, reserve, restore_offset, release = FRAME[isa][name]
    if (min(request, output) < 0 or request % 8 or output % 8 or abs(request - output) < 8
            or max(request, output) + 8 > frame):
        raise ValueError(f"invalid registered argument frame for {name}")
    if name == CONN:
        prefix, suffix = reserve, release
    elif isa == "x86_64":
        prefix = f"53 55 4154 4155 4156 4157 {reserve}"
        suffix = f"{release} 415f 415e 415d 415c 5d 5b c3"
    elif isa == "arm64":
        prefix = f"{reserve} 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb"
        suffix = f"a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 {release} d65f03c0"
    else:
        prefix = f"{reserve} e006 e422 e826 ec4a f04e f452 f856 fc5a"
        suffix = f"6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 {release} 8082"
    for address, encoded in ((start, prefix), (start + restore_offset, suffix)):
        position = at[address]
        words = encoded.split()
        if [row[1] for row in listing[position:position + len(words)]] != words:
            raise ValueError(f"changed frame setup or restoration for {name}")


def checked_model(path, isa):
    model = json.loads(path.read_text())
    if set(model) != set(CALLS):
        raise ValueError("expected all three independently exported ISA images")
    return bytes(model[isa])


def macos_vector_address(runner, symbol, length):
    link_map = runner.with_suffix(".map").read_text()
    objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", link_map, re.M))
    if symbol == WRAPPER:
        symbol = "_" + symbol
    rows = re.findall(r"^0x([0-9a-fA-F]+)\s+0x([0-9a-fA-F]+)\s+\[\s*(\d+)\]\s+"
                      + re.escape(symbol) + r"$", link_map, re.M)
    if len(rows) != 1:
        raise ValueError(f"{runner}: expected one vector definition of {symbol}")
    address, extent, owner = rows[0]
    if int(extent, 16) < length or Path(objects.get(owner, "")).name != "noise-out-test.o":
        raise ValueError(f"{runner}: incorrect vector object or extent for {symbol}")
    return int(address, 16)


def check(args, runner, vector=False):
    isa = args.target.split("-", 1)[1]
    model = checked_model(args.model, isa)
    listing = shared["disassembly"](runner, args.objdump, isa)
    at = {address: index for index, (address, _, _) in enumerate(listing)}

    def address(symbol, length=1):
        if vector and args.target.startswith("macos-"):
            return macos_vector_address(runner, symbol, length)
        return shared["linked_address"](runner, args.target, length, args.nm, symbol)

    leaf = address(ENTRY, len(model))
    if shared["text_bytes"](runner, leaf, len(model), args.objdump) != model:
        raise ValueError("linked reservation instructions differ from the reviewed image")

    if vector:
        wrapper = at[address(WRAPPER)]
        match = JUMP.match(listing[wrapper][2])
        if match is None or int(match[1], 16) != leaf:
            raise ValueError("vector entry does not tail-call the reviewed reservation image")

    owners = {name: address(name) for name in (BEGIN, MESSAGE, CONN)}
    for name, start in owners.items():
        check_frame(isa, name, start, listing, at)
    observed = {source for source, _, op in listing
                if (match := CALL.match(op)) and int(match[1], 16) == leaf}
    expected = {owners[name] + off for name, off, _, _, _ in CALLS[isa]}
    if observed != expected:
        raise ValueError(f"unexpected resolved reservation call sites {sorted(observed)}")

    for name, off, fail, setup, consume in CALLS[isa]:
        position = at[owners[name] + off]
        leading, trailing = setup.split(), consume.split()
        if ([row[1] for row in listing[position - len(leading):position]] != leading or
                [row[1] for row in listing[position + 1:position + 1 + len(trailing)]] != trailing):
            raise ValueError(f"changed argument setup or output consumer for {name}+{off:#x}")
        branch = listing[position + (2 if isa == "x86_64" else 1)][2]
        target = re.search(r"0x([0-9a-f]+)(?: |$)", branch)
        if target is None or int(target[1], 16) != owners[name] + fail:
            raise ValueError(f"changed shortage edge for {name}+{off:#x}")

    return {"target": args.target,
            "image_sha256": hashlib.sha256(model).hexdigest(),
            "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
            "callers": [[name, off, fail] for name, off, fail, _, _ in CALLS[isa]]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--runner", type=Path, required=True)
    parser.add_argument("--vectors", type=Path)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    ordinary = check(args, args.runner)
    record = {"target": args.target, "ordinary": ordinary}
    if args.vectors is not None:
        record["vectors"] = check(args, args.vectors, vector=True)
    print(json.dumps(record, sort_keys=True))


if __name__ == "__main__":
    main()
