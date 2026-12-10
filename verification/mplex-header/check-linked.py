#!/usr/bin/env python3
"""Verify both direct call destinations and the linked wrapper/callee bytes."""

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SYMBOL = 'libp2p_mplex_header'
SPECS = {
    'x86_64': '4883ec18 48893c24 4889742408 e8eea0ffff 488b3c24 488b742408 4883c708 '
              '4883c618 e8d8a0ffff 4883c418 c3',
    'arm64': 'a9be7bfd 910003fd a90107e0 97ffe68d a94107e0 91002000 91006021 97ffe689 a8c27bfd d65f03c0',
    'riscv64': '1101 ec06 e02a e42e af9fa0ef 6502 65a2 0521 05e1 aedfa0ef 60e2 6105 8082',
}
CALLS = {'x86_64': (13, 35), 'arm64': (12, 28), 'riscv64': (8, 20)}


def signed(value, bits):
    return value - (1 << bits) if value >= 1 << (bits - 1) else value


def call_target(isa, address, instruction):
    if isa == 'x86_64':
        if instruction[0] != 0xe8:
            raise ValueError('expected direct x86-64 CALL rel32')
        return address + 5 + int.from_bytes(instruction[1:], 'little', signed=True)
    word = int.from_bytes(instruction, 'little')
    if isa == 'arm64':
        if word >> 26 != 0x25:
            raise ValueError('expected direct ARM64 BL')
        return address + 4 * signed(word & ((1 << 26) - 1), 26)
    if word & 0xfff != 0xef:
        raise ValueError('expected direct RISC-V JAL with ra destination')
    delta = ((word >> 31) << 20) | ((word >> 12 & 0xff) << 12) | \
            ((word >> 20 & 1) << 11) | ((word >> 21 & 0x3ff) << 1)
    return address + signed(delta, 21)


def expected(isa):
    tokens = SPECS[isa].split()
    if isa == 'x86_64':
        return bytes.fromhex(''.join(tokens))
    return b''.join(int(part, 16).to_bytes(len(part) // 2, 'little') for part in tokens)


def verify(target, build, objdump, nm):
    os_name, isa = target.split('-', 1)
    runner = build / target / ('runner.exe' if os_name == 'windows' else 'runner')
    script = ROOT / 'tests/verify/varint_put_linked_image.py'
    spec = importlib.util.spec_from_file_location('varint_put_linked_image', script)
    writer = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(writer)

    callee_image = writer.expected_image(isa)
    callee_address = writer.linked_address(runner, target, len(callee_image), nm)
    if writer.text_bytes(runner, callee_address, len(callee_image), objdump) != callee_image:
        raise ValueError(f'{target}: linked varint writer differs from the previously proved image')

    template = expected(isa)
    writer.SYMBOL = SYMBOL
    address = writer.linked_address(runner, target, len(template), nm)
    actual = writer.text_bytes(runner, address, len(template), objdump)
    width = 5 if isa == 'x86_64' else 4
    for offset in CALLS[isa]:
        end = offset + width
        actual_target = call_target(isa, address + offset, actual[offset:end])
        if actual_target != callee_address:
            raise ValueError(f'{target}: call at {address + offset:#x} targets {actual_target:#x}')
    if actual != template:
        raise ValueError(f'{target}: linked wrapper instruction bytes differ')
    return {
        'target': target, 'function': SYMBOL, 'address': address, 'image_bytes': len(actual),
        'image_sha256': hashlib.sha256(actual).hexdigest(), 'call_offsets': CALLS[isa],
        'callee': 'libp2p_varint_put', 'callee_address': callee_address,
        'callee_image_sha256': hashlib.sha256(callee_image).hexdigest(),
        'runner_sha256': hashlib.sha256(runner.read_bytes()).hexdigest(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('target')
    parser.add_argument('--build', type=Path, default=ROOT / 'build')
    parser.add_argument('--objdump', default='llvm-objdump')
    parser.add_argument('--nm', default='llvm-nm')
    args = parser.parse_args()
    print(json.dumps(verify(args.target, args.build, args.objdump, args.nm), sort_keys=True))


if __name__ == '__main__':
    main()
