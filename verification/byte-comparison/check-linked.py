#!/usr/bin/env python3
"""Compare the complete linked helper with the exported Lean image."""

import argparse
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tests/verify'))
from varint_put_linked_image import TARGETS, linked_address, text_bytes

SYMBOL = 'libp2p_compare'
CALLEE = 'libp2p_equal'


def signed(value, width):
    return value - (1 << width) if value >> (width - 1) else value


def call_target(isa, entry, image):
    if isa == 'x86_64':
        site = 60
        if image[site] != 0xe8:
            raise ValueError('expected a near direct x86-64 call')
        return entry + site + 5 + int.from_bytes(image[site + 1:site + 5], 'little', signed=True)
    if isa == 'arm64':
        site = 100
        word = int.from_bytes(image[site:site + 4], 'little')
        if word >> 26 != 0b100101:
            raise ValueError('expected an ARM64 branch with link')
        return entry + site + 4 * signed(word & ((1 << 26) - 1), 26)
    site = 68
    word = int.from_bytes(image[site:site + 4], 'little')
    if word & 0xfff != 0x0ef:
        raise ValueError('expected a RISC-V JAL writing ra')
    offset = ((word >> 31) << 20 | ((word >> 12) & 0xff) << 12 |
              ((word >> 20) & 1) << 11 | ((word >> 21) & 0x3ff) << 1)
    return entry + site + signed(offset, 21)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('target', choices=TARGETS)
    parser.add_argument('--model', type=Path, required=True)
    parser.add_argument('--callee-model', type=Path, required=True)
    parser.add_argument('--build', type=Path, default=ROOT / 'build')
    parser.add_argument('--objdump', default='llvm-objdump')
    parser.add_argument('--nm', default='llvm-nm')
    args = parser.parse_args()

    os_name, isa = args.target.split('-', 1)
    runner = args.build / args.target / ('runner.exe' if os_name == 'windows' else 'runner')
    expected = bytes(json.loads(args.model.read_text())[isa])
    address = linked_address(runner, args.target, len(expected), args.nm, symbol=SYMBOL)
    callee_bytes = bytes(json.loads(args.callee_model.read_text())[isa])
    callee = linked_address(runner, args.target, len(callee_bytes), args.nm, symbol=CALLEE)
    if address < callee + len(callee_bytes) and callee < address + len(expected):
        raise ValueError(f'{args.target}: caller and callee images overlap')
    if text_bytes(runner, callee, len(callee_bytes), args.objdump) != callee_bytes:
        raise ValueError(f'{args.target}: {CALLEE} linked bytes differ at {callee:#x}')
    actual = text_bytes(runner, address, len(expected), args.objdump)
    if actual != expected:
        raise ValueError(f'{args.target}: {SYMBOL} linked bytes differ at {address:#x}')
    if call_target(isa, address, actual) != callee:
        raise ValueError(f'{args.target}: linked call does not target {CALLEE}')
    print(json.dumps({
        'target': args.target,
        'entry': SYMBOL,
        'address': address,
        'callee': CALLEE,
        'callee_address': callee,
        'callee_image_sha256': hashlib.sha256(callee_bytes).hexdigest(),
        'image_sha256': hashlib.sha256(actual).hexdigest(),
        'image_bytes': len(actual),
        'runner_sha256': hashlib.sha256(runner.read_bytes()).hexdigest(),
    }, sort_keys=True))


if __name__ == '__main__':
    main()
