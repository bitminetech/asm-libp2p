#!/usr/bin/env python3
"""Extract and compare the observed-address leaf in an exact linked runner."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy

shared = runpy.run_path(str(Path(__file__).with_name('varint_put_linked_image.py')))
ROOT, TARGETS = shared['ROOT'], shared['TARGETS']
check_x86_disassembly = shared['check_x86_disassembly']
linked_address, text_bytes = shared['linked_address'], shared['text_bytes']


SYMBOL = 'libp2p_observed'
X86_INSTRUCTIONS = (
    (0, 3, 'mov r8, qword ptr [rsi]'),
    (3, 3, 'mov r9, qword ptr [rdi]'),
    (6, 4, 'mov r10, qword ptr [rdi + 0x8]'),
    (10, 4, 'mov rax, qword ptr [rdi + 0x10]'),
    (14, 4, 'mov r11, qword ptr [rdi + 0x18]'),
    (18, 3, 'mov rdi, rdx'),
    (21, 8, 'mov qword ptr [rdi + 0x8], 0x0'),
    (29, 8, 'mov qword ptr [rdi + 0x10], 0x0'),
    (37, 8, 'mov qword ptr [rdi + 0x18], 0x0'),
    (45, 4, 'add rdx, 0x8'),
    (49, 4, 'cmp r9, 0x6'),
    (53, 2, 'je +67'),
    (55, 3, 'mov byte ptr [rdx], 0x4'),
    (58, 3, 'mov dword ptr [rdx + 0x1], eax'),
    (61, 4, 'add rdx, 0x5'),
    (65, 2, 'jmp +82'),
    (67, 3, 'mov byte ptr [rdx], 0x29'),
    (70, 4, 'mov qword ptr [rdx + 0x1], rax'),
    (74, 4, 'mov qword ptr [rdx + 0x9], r11'),
    (78, 4, 'add rdx, 0x11'),
    (82, 3, 'test r8, r8'),
    (85, 2, 'jne +95'),
    (87, 3, 'mov byte ptr [rdx], 0x6'),
    (90, 3, 'inc rdx'),
    (93, 2, 'jmp +106'),
    (95, 3, 'mov byte ptr [rdx], -0x6f'),
    (98, 4, 'mov byte ptr [rdx + 0x1], 0x2'),
    (102, 4, 'add rdx, 0x2'),
    (106, 3, 'mov rax, r10'),
    (109, 2, 'mov ecx, eax'),
    (111, 3, 'shr ecx, 0x8'),
    (114, 2, 'mov byte ptr [rdx], cl'),
    (116, 3, 'mov byte ptr [rdx + 0x1], al'),
    (119, 4, 'add rdx, 0x2'),
    (123, 3, 'test r8, r8'),
    (126, 2, 'je +139'),
    (128, 3, 'mov byte ptr [rdx], -0x33'),
    (131, 4, 'mov byte ptr [rdx + 0x1], 0x3'),
    (135, 4, 'add rdx, 0x2'),
    (139, 3, 'sub rdx, rdi'),
    (142, 4, 'sub rdx, 0x8'),
    (146, 3, 'mov qword ptr [rdi], rdx'),
    (149, 2, 'xor eax, eax'),
    (151, 1, 'ret'),
)

def model_image(root, isa):
    model, width = {'arm64': ('ARM64', 4), 'x86_64': ('X86_64', 1), 'riscv64': ('RISCV64', 1)}[isa]
    source = (root / f'lean/Models/Observed{model}.lean').read_text()
    match = re.search(r'def image : List (?:UInt8|\(BitVec 32\)) :=\s*\[([^]]+)\]', source)
    if not match:
        raise ValueError(f'missing {model} model image')
    return b''.join(int(word, 16).to_bytes(width, 'little')
                    for word in re.findall(r'0x[0-9a-fA-F]+', match[1]))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('target', choices=TARGETS)
    parser.add_argument('--runner', type=Path)
    source = parser.add_mutually_exclusive_group()
    source.add_argument('--model-root', type=Path, default=ROOT)
    source.add_argument('--model', type=Path, help='Image exported by the pinned Lean checker')
    parser.add_argument('--objdump', default='llvm-objdump')
    parser.add_argument('--nm', default='llvm-nm')
    args = parser.parse_args()
    os_name, isa = args.target.split('-', 1)
    runner = args.runner or ROOT / 'build' / args.target / ('runner.exe' if os_name == 'windows' else 'runner')
    if args.model:
        model = json.loads(args.model.read_text())
        if model['target'] != isa:
            raise ValueError(f'{args.target}: model ISA does not match')
        expected = bytes(model['bytes'])
    else:
        expected = model_image(args.model_root, isa)
    address = linked_address(runner, args.target, len(expected), args.nm, SYMBOL)
    actual = text_bytes(runner, address, len(expected), args.objdump)
    if actual != expected:
        raise ValueError(f'{args.target}: linked instruction bytes differ at {address:#x}')
    result = {
        'target': args.target,
        'entry': SYMBOL,
        'address': address,
        'image_bytes': len(actual),
        'image_sha256': hashlib.sha256(actual).hexdigest(),
        'runner_sha256': hashlib.sha256(runner.read_bytes()).hexdigest(),
    }
    if isa == 'x86_64':
        result['decoded_instructions'] = check_x86_disassembly(
            runner, address, len(actual), args.objdump, X86_INSTRUCTIONS)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
