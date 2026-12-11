#!/usr/bin/env python3
"""Check the type-2 header entry, its callers and the shared writer edges."""

import argparse
import json
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
PB = runpy.run_path(str(HERE.parent / "pb-varint/check-linked.py"))
SYMBOL = "libp2p_pb_head"

CALLERS = {
    "libp2p_gs_rpc": ("libp2p_gs_send_sub", (1, 1, 1)),
    "libp2p_gs_send_graft": ("libp2p_gs_send_prune", (0, 0, 0)),
    "libp2p_gs_send_prune": ("libp2p_gs_send_ids", (1, 1, 1)),
    "libp2p_gs_send_ids": ("libp2p_gs_idontwant", (1, 0, 0)),
}

# Each signature shifts the raw field, adds wire type 2, stores the key and
# length, saves the wire cursor and sets up both aligned pointer arguments.
ADAPTER_BYTES = {
    "x86_64": (
        "48c1e603 4883c602 4889742420 4889542428 48897c2460 488d7c2420 488d742430",
        "48c1e603 4883c602 4889742430 4889542438 48897c2470 488d7c2430 488d742440",
    ),
    "arm64": (
        "21f07dd3 21080091 e10b06a9 e05300f9 e0830191 e1c30191",
        "21f07dd3 21080091 e10b07a9 e05b00f9 e0c30191 e1030291",
    ),
    "riscv64": (
        "8e05 8905 aef8 b2fc 2af9 8818 0c01",
        "8e05 8905 2ee1 32e5 aae1 0801 0c09",
    ),
}


def mac_address(runner):
    linkmap = runner.with_suffix(".map").read_text()

    def entry(name):
        rows = re.findall(
            r"^0x([0-9A-Fa-f]+)\s+0x([0-9A-Fa-f]+)\s+\[\s*(\d+)\]\s+" + name + r"$",
            linkmap, re.M,
        )
        if len(rows) != 1:
            raise ValueError(f"{name}: expected one Mach-O link-map entry")
        return int(rows[0][0], 16), int(rows[0][1], 16), int(rows[0][2])

    address, extent, owner = entry(SYMBOL)
    shared_address, shared_extent, shared_owner = entry(PB["MPLEX"])
    # The prior linked verifier already checked the shared owner's archive
    # member and full extent, along with the third alias's ownership.
    if address != shared_address or owner != shared_owner or extent not in (0, shared_extent):
        raise ValueError("the protobuf header alias must name the same owning text range")
    return address


def verify(target, build, model, objdump, nm):
    record = PB["verify"](target, build, model, objdump, nm)
    os_name, isa = target.split("-", 1)
    runner = build / target / ("runner.exe" if os_name == "windows" else "runner")
    address = mac_address(runner) if os_name == "macos" else PB["symbol"](runner, target, SYMBOL, nm)
    if address != record["address"]:
        raise ValueError("all three names must resolve to the shared paired writer")
    width = 5 if isa == "x86_64" else 4
    isa_index = tuple(ADAPTER_BYTES).index(isa)
    edges = {}
    for caller, (following, indices) in CALLERS.items():
        start = PB["symbol"](runner, target, caller, nm)
        end = PB["symbol"](runner, target, following, nm)
        if not 0 < end - start <= 640:
            raise ValueError(f"{caller}: unexpected function bounds")
        data = PB["TEXT"](runner, start, end - start, objdump)
        signature = bytes.fromhex(ADAPTER_BYTES[isa][indices[isa_index]])
        if data.count(signature) != 1:
            raise ValueError(f"{caller}: expected one exact type-2 key adapter")
        offset = data.index(signature) + len(signature)
        instruction = data[offset:offset + width]
        if len(instruction) != width:
            raise ValueError(f"{caller}: truncated call after key preparation")
        destination = PB["PAIR"]["call_target"](isa, start + offset, instruction)
        if destination != address:
            raise ValueError(f"{caller}: adapter call does not reach the protobuf header address")
        edges[caller] = {"call_address": start + offset, "target": address}
    return dict(record, function=SYMBOL, header_alias_address=address, aliases=[PB["MPLEX"], PB["PB"]],
                callers=edges, varint_callers=record["callers"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target")
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--build", type=Path, default=HERE.parents[1] / "build")
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    print(json.dumps(verify(args.target, args.build, json.loads(args.model.read_text()),
                            args.objdump, args.nm), sort_keys=True))


if __name__ == "__main__":
    main()
