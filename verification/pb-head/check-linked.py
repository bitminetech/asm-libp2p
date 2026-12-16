#!/usr/bin/env python3
"""Check the type-2 header entry, its callers and the shared writer edges."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
PB = runpy.run_path(str(HERE.parent / "pb-varint/check-linked.py"))
SYMBOL = "libp2p_pb_head"

# The final type-2 caller now encodes its own control header.
INLINE_IDS = {
    "arm64": [
        228,
        "39902683fa8e9bbccf46ddd7822876b293787f6d387e730c2da8df58ad684324"
    ],
    "x86_64": [
        227,
        "2605439e84883a2644f7c9b1b1e2208373764772db7d0d0bcc6c54ed46876076"
    ],
    "riscv64": [
        232,
        "4968fadbb0683125dbd7a3ebfd77ecdd79982c0de6fd8b25dd109dbafabf32e6"
    ]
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
    ids = PB["symbol"](runner, target, "libp2p_gs_send_ids", nm)
    size, digest = INLINE_IDS[isa]
    if hashlib.sha256(PB["TEXT"](runner, ids, size, objdump)).hexdigest() != digest:
        raise ValueError("unexpected inline control header encoder")
    return dict(record, function=SYMBOL, header_alias_address=address, aliases=[PB["MPLEX"], PB["PB"]],
                callers={}, inline_ids=ids, varint_callers=record["callers"])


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
