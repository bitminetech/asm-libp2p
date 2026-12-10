#!/usr/bin/env python3
"""Guard the helper's instruction image in all seven relocatable objects.

This is a regression check, not an independently pinned proof closure or a
check of final linked artifacts. Run using the pinned build image.
"""
import re
import subprocess

IMAGES = {
    "x86_64": "4c8b0f 4c8b16 4c8b1a 488b09 41c60000 45884801 6641c1c208 6645895002 410fcb 45895804 0fc9 41894808 31c0 c3",
    "arm64": "f9400009 f940002a f940004b f940006c 3900009f 39000489 5ac0054a 7900048a 5ac0096b b900048b 5ac0098c b900088c d2800000 d65f03c0",
    "riscv64": "00053283 0005b303 00063383 0006be03 00070023 005700a3 00835e93 01d70123 006701a3 0183de93 01d70223 0103de93 01d702a3 0083de93 01d70323 007703a3 018e5e93 01d70423 010e5e93 01d704a3 008e5e93 01d70523 01c705a3 4501 8082",
}


def check(target: str, isa: str) -> None:
    path = f"build/{target}/libp2p.o"
    result = subprocess.check_output(
        ["llvm-objdump", "-dr", "--disassemble-symbols=libp2p_yamux_header", path],
        text=True,
    )
    marker = re.search(r"^[0-9a-f]+ <libp2p_yamux_header>:$", result, re.M)
    if marker is None:
        raise ValueError(f"{target}: helper symbol missing")
    actual = []
    returned = False
    for line in result[marker.end():].splitlines():
        if re.search(r"\bR_[A-Z0-9_]+\b", line):
            raise ValueError(f"{target}: relocation within helper: {line}")
        match = re.match(r"\s*[0-9a-f]+:\s+([0-9a-f ]+)\s+\t([^\s]+)", line)
        if not match:
            continue
        actual.append("".join(match.group(1).split()))
        if match.group(2) in ("ret", "retq"):
            returned = True
            break
    if not returned or actual != IMAGES[isa].split():
        raise ValueError(f"{target}: instruction image differs: {actual}")
    print(f"{target}: helper image matches")


if __name__ == "__main__":
    for os_name, isas in (("linux", ("x86_64", "arm64", "riscv64")),
                          ("windows", ("x86_64", "arm64")),
                          ("macos", ("x86_64", "arm64"))):
        for isa in isas:
            check(f"{os_name}-{isa}", isa)
