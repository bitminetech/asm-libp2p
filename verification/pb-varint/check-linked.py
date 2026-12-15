#!/usr/bin/env python3
"""Bind both local names, the paired writer edges and the protobuf caller adapters."""

import argparse
import json
from pathlib import Path
import re
import runpy
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PAIR = runpy.run_path(str(HERE.parent / 'mplex-header/check-linked.py'))
WRITER = runpy.run_path(str(ROOT / 'tests/verify/varint_put_linked_image.py'))
ADDRESS = WRITER['linked_address']
TEXT = WRITER['text_bytes']
PB = 'libp2p_pb_varint'
MPLEX = 'libp2p_mplex_header'

# Each signature shifts the raw field by three, writes the two aligned input
# words, saves the wire cursor and passes the input and output addresses.
CALLERS = {
    'libp2p_gs_send_prune': ('libp2p_gs_send_ids', {
        'x86_64': '48c1e603 4889742430 4889542438 48897c2470 488d7c2430 488d742440',
        'arm64': '21f07dd3 e10b07a9 e05b00f9 e0c30191 e1030291',
        'riscv64': '8e05 2ee1 32e5 aae1 0801 0c09',
    }),
}


# KeyProto now encodes both fields inline. Bind the entire call-free image.
KEY_PROTO = {
    'arm64': '030040f9040440f92100048b060180d246200039647c00d144240039460280d246280039432c003964100091440000f945300091020080d25f0003eba000005426686238a668223842040091fbffff17000080d2c0035fd6',
    'x86_64': '488b0f4c8b47084c01c6c64208084c8d41e144884209c6420a12884a0b4c8d41044c89024c8d4a0cb8000000004839c8740f4c0fb60406458804014883c001ebec31c0c3',
    'riscv64': '14611865ba95214823040601138716fea304e600494823050601a305d6001387460018e29307c6000146630cd600b388c50083c808003388c700230018010506edb701458280',
}


def symbol(runner, target, name, nm):
    return ADDRESS(runner, target, 1, nm, symbol=name)


def mac_alias(runner, address, size):
    linkmap = runner.with_suffix('.map').read_text()
    objects = {int(index): path for index, path in re.findall(r'^\[\s*(\d+)\]\s+(.+)$', linkmap, re.M)}

    def entry(name):
        pattern = (r'^0x([0-9A-Fa-f]+)\s+0x([0-9A-Fa-f]+)\s+\[\s*(\d+)\]\s+'
                   + re.escape(name) + r'$')
        entries = re.findall(pattern, linkmap, re.M)
        if len(entries) != 1:
            raise ValueError(f'{name}: expected one text entry in the macOS link map')
        return tuple(int(item, radix) for item, radix in zip(entries[0], (16, 16, 10)))

    pb, extent, pb_object = entry(PB)
    mplex, owning_extent, mplex_object = entry(MPLEX)
    if (pb != address or mplex != pb or extent not in (0, owning_extent) or owning_extent < size
            or pb_object != mplex_object
            or not objects.get(pb_object, '').endswith('libasm-libp2p.a(libp2p.o)')):
        raise ValueError('the two link-map names must share the text extent owned by the core object')
    return pb


def verify(target, build, model, objdump, nm):
    record = PAIR['verify'](target, build, model, objdump, nm)
    os_name, isa = target.split('-', 1)
    runner = build / target / ('runner.exe' if os_name == 'windows' else 'runner')
    address = record['address']
    if os_name == 'macos':
        alias = mac_alias(runner, address, record['image_bytes'])
    else:
        alias = symbol(runner, target, PB, nm)
    if alias != address:
        raise ValueError('the protobuf name must have the proved paired writer entry address')
    width = 5 if isa == 'x86_64' else 4
    inline = bytes.fromhex(KEY_PROTO[isa])
    key = symbol(runner, target, 'libp2p_key_proto', nm)
    if TEXT(runner, key, len(inline), objdump) != inline:
        raise ValueError('unexpected PublicKey encoder or call to the paired writer')
    edges = {}
    for name, (following, signatures) in CALLERS.items():
        start = symbol(runner, target, name, nm)
        end = symbol(runner, target, following, nm)
        if end - start != {"x86_64": 560, "arm64": 512, "riscv64": 368}[isa]:
            raise ValueError(f'{name}: unexpected function bounds')
        signature = bytes.fromhex(signatures[isa])
        image = TEXT(runner, start, end - start, objdump)
        if image.count(signature) != 1:
            raise ValueError(f'{name}: the caller must contain one exact key adapter')
        offset = image.index(signature) + len(signature)
        instruction = image[offset:offset + width]
        if len(instruction) != width or PAIR['call_target'](isa, start + offset, instruction) != alias:
            raise ValueError(f'{name}: the call after key preparation must reach the protobuf entry')
        edges[name] = {'call_address': start + offset, 'target': alias}
    return dict(record, function=PB, alias_of=MPLEX, alias_address=alias, callers=edges)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('target')
    parser.add_argument('--model', type=Path, required=True)
    parser.add_argument('--build', type=Path, default=ROOT / 'build')
    parser.add_argument('--objdump', default='llvm-objdump')
    parser.add_argument('--nm', default='llvm-nm')
    args = parser.parse_args()
    print(json.dumps(verify(args.target, args.build, json.loads(args.model.read_text()),
                            args.objdump, args.nm), sort_keys=True))


if __name__ == '__main__':
    main()
