#!/usr/bin/env python3
"""Verify both direct call destinations and the linked wrapper/callee bytes."""

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SYMBOL = 'libp2p_mplex_header'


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
    if isa != 'riscv64' or word & 0xfff != 0xef:
        raise ValueError('expected direct RISC-V JAL with ra destination')
    delta = ((word >> 31) << 20) | ((word >> 12 & 0xff) << 12) | \
            ((word >> 20 & 1) << 11) | ((word >> 21 & 0x3ff) << 1)
    return address + signed(delta, 21)


def encode_call(isa, instruction_address, writer_address):
    delta = writer_address - instruction_address
    if isa == 'x86_64':
        return b'\xe8' + (delta - 5).to_bytes(4, 'little', signed=True)
    if isa == 'arm64':
        if delta % 4 or not -(1 << 27) <= delta < 1 << 27:
            raise ValueError('ARM64 BL destination is unaligned or out of range')
        return (0x94000000 | ((delta // 4) & 0x3ffffff)).to_bytes(4, 'little')
    if isa != 'riscv64' or delta % 2 or not -(1 << 20) <= delta < 1 << 20:
        raise ValueError('RISC-V JAL destination is unaligned or out of range')
    immediate = delta & 0x1fffff
    word = ((immediate >> 20) << 31) | (((immediate >> 1) & 0x3ff) << 21) | \
           (((immediate >> 11) & 1) << 20) | (((immediate >> 12) & 0xff) << 12) | 0xef
    return word.to_bytes(4, 'little')


def instantiated_template(expected, isa, address, callee_address):
    template = bytearray(expected['wrapper'])
    for offset in expected['call_offsets']:
        instruction = encode_call(isa, address + offset, callee_address)
        if isa == 'x86_64' and (address + offset + 5 - callee_address) % (1 << 64) in expected['writer_sites']:
            raise ValueError('x86-64 wrapper return address overlaps a writer instruction start')
        reference_writer = address - expected['writer_back']
        fixed = encode_call(isa, address + offset, reference_writer)
        if template[offset:offset + len(instruction)] != fixed:
            raise ValueError('registered fixed call bytes differ from the placement codec')
        template[offset:offset + len(instruction)] = instruction
    return bytes(template)


def verify(target, build, model, objdump, nm):
    os_name, isa = target.split('-', 1)
    runner = build / target / ('runner.exe' if os_name == 'windows' else 'runner')
    script = ROOT / 'tests/verify/varint_put_linked_image.py'
    spec = importlib.util.spec_from_file_location('varint_put_linked_image', script)
    writer = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(writer)

    expected = model[isa]
    template = bytes(expected['wrapper'])
    callee_image = bytes(expected['writer'])
    call_offsets = expected['call_offsets']
    width = 5 if isa == 'x86_64' else 4
    if len(call_offsets) != 2 or not 0 <= call_offsets[0] <= call_offsets[1] - width or \
            call_offsets[1] + width > len(template):
        raise ValueError(f'{target}: expected two distinct direct calls')
    if callee_image != writer.expected_image(isa):
        raise ValueError(f'{target}: Lean writer bytes differ from the existing artifact registration')
    callee_address = writer.linked_address(runner, target, len(callee_image), nm)
    if writer.text_bytes(runner, callee_address, len(callee_image), objdump) != callee_image:
        raise ValueError(f'{target}: linked varint writer differs from the previously proved image')

    writer.SYMBOL = SYMBOL
    address = writer.linked_address(runner, target, len(template), nm)
    alignment = {'x86_64': 1, 'arm64': 4, 'riscv64': 2}[isa]
    if address % alignment or callee_address % alignment:
        raise ValueError(f'{target}: unaligned wrapper or writer entry')
    actual = writer.text_bytes(runner, address, len(template), objdump)
    if expected.get('placement') is True:
        template = instantiated_template(expected, isa, address, callee_address)
    elif address - expected['writer_back'] != callee_address:
        raise ValueError(f'{target}: writer symbol differs from the model relocation')
    for offset in call_offsets:
        end = offset + width
        actual_target = call_target(isa, address + offset, actual[offset:end])
        if actual_target != callee_address:
            raise ValueError(f'{target}: call at {address + offset:#x} targets {actual_target:#x}')
    if actual != template:
        raise ValueError(f'{target}: linked wrapper instruction bytes differ')
    return {
        'target': target, 'function': SYMBOL, 'address': address, 'image_bytes': len(actual),
        'image_sha256': hashlib.sha256(actual).hexdigest(), 'call_offsets': call_offsets,
        'callee': 'libp2p_varint_put', 'callee_address': callee_address,
        'writer_delta': callee_address - address,
        'callee_image_sha256': hashlib.sha256(callee_image).hexdigest(),
        'runner_sha256': hashlib.sha256(runner.read_bytes()).hexdigest(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('target')
    parser.add_argument('--model', type=Path, required=True)
    parser.add_argument('--build', type=Path, default=ROOT / 'build')
    parser.add_argument('--objdump', default='llvm-objdump')
    parser.add_argument('--nm', default='llvm-nm')
    args = parser.parse_args()
    print(json.dumps(verify(args.target, args.build, json.loads(args.model.read_text()), args.objdump, args.nm), sort_keys=True))


if __name__ == '__main__':
    main()
