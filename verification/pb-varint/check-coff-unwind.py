#!/usr/bin/env python3
"""Regress COFF unwind ownership for the local paired-writer alias."""

from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[2]
CHECK = runpy.run_path(str(ROOT / "platform/check.py"))["coff_unwind_starts"]
OWNER = "libp2p_mplex_header"
ALIAS = "libp2p_pb_varint"
OFFSET = 64


def symbol(name, value, section, kind):
    return f"""  Symbol {{
    Name: {name}
    Value: {value}
    Section: .text ({section})
    BaseType: Null (0x0)
    ComplexType: {kind} (0x0)
  }}
"""


def check(start, metadata, *, position=OFFSET, section=1, duplicate="", extra_symbols="", expect=True):
    record = f"  RuntimeFunction {{\n    {start}\n{metadata}\n  }}\n"
    symbols = symbol(OWNER, OFFSET, 1, "Function") + symbol(ALIAS, position, section, "Null")
    CHECK.__globals__["run"] = lambda _, option, obj: (
        record + duplicate if option == "--unwind" else symbols + extra_symbols
    )
    result = CHECK("paired-writer.o", {OWNER: (OFFSET, False), ALIAS: (position, False)})
    assert OWNER in result
    assert (ALIAS in result) == expect, result


for start, metadata in (
    (f"StartAddress: {OWNER} (0x4)", f"    EndAddress: {OWNER} +0x2D (0x8)\n    UnwindInfo {{}}"),
    (f"Function: {OWNER} (0x40)", "    Fragment: No\n    FunctionLength: 40"),
):
    check(start, metadata)
    check(start, metadata, position=OFFSET + 1, expect=False)
    check(start, metadata, section=2, expect=False)
    check(start, metadata, duplicate=f"  RuntimeFunction {{\n    {start}\n{metadata}\n  }}", expect=False)
    check(start, metadata, extra_symbols=symbol(ALIAS, OFFSET, 2, "Null"), expect=False)
    check(start, "", expect=False)

print("COFF UNWIND PASS direct starts, aliases, interior addresses and ambiguous owners")
