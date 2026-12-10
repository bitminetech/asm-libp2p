#!/usr/bin/env python3
"""Bind the RISC-V proof image to the archive and linked runner; not an equal claim."""
import re
import subprocess
import sys
import struct
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OBJECT = Path('build/linux-riscv64/libp2p.o')
ARCHIVE = Path('build/linux-riscv64/libasm-libp2p.a')
RUNNER = Path('build/linux-riscv64/runner')


def run(*args):
    return subprocess.check_output(args, cwd=ROOT)


def symbol(path):
    lines = run('llvm-nm', '-S', str(path)).decode().splitlines()
    matches = [re.fullmatch(r'([0-9a-fA-F]+)\s+([0-9a-fA-F]+)\s+[tT]\s+libp2p_varint_put', line)
               for line in lines]
    matches = [m for m in matches if m]
    if len(matches) != 1 or int(matches[0].group(2), 16) != 52:
        raise ValueError(f'{path}: missing, duplicate, or wrong-sized symbol')
    return int(matches[0].group(1), 16)


def section(path):
    data = (ROOT / path).read_bytes()
    if data[:6] != b'\x7fELF\x02\x01':
        raise ValueError(f'{path}: expected ELF64 little-endian')
    header = struct.unpack_from('<16sHHIQQQIHHHHHH', data, 0)
    shoff, shentsize, shnum, shstrndx = header[6], header[11], header[12], header[13]
    if shentsize != 64 or shstrndx >= shnum or shoff + shnum * shentsize > len(data):
        raise ValueError(f'{path}: invalid section table')
    sections = [struct.unpack_from('<IIQQQQIIQQ', data, shoff + i * 64) for i in range(shnum)]
    strings = sections[shstrndx]
    if strings[4] + strings[5] > len(data):
        raise ValueError(f'{path}: truncated section names')
    names = data[strings[4]:strings[4] + strings[5]]
    matches = []
    for entry in sections:
        name_end = names.find(b'\0', entry[0])
        if name_end >= 0 and names[entry[0]:name_end] == b'.text':
            matches.append(entry)
    if len(matches) != 1:
        raise ValueError(f'{path}: missing or duplicate text section')
    entry = matches[0]
    if entry[4] + entry[5] > len(data):
        raise ValueError(f'{path}: truncated text section')
    return entry[3], data[entry[4]:entry[4] + entry[5]]


def main():
    source = (ROOT / 'lean/Models/VarintPutRISCV64.lean').read_text()
    match = re.search(r'def image : List UInt8 :=\s*\[([^]]+)\]', source)
    if not match:
        raise ValueError('missing RISC-V model image')
    expected = bytes(int(x, 16) for x in re.findall(r'0x[0-9a-fA-F]+', match.group(1)))
    if len(expected) != 52:
        raise ValueError('unexpected model image length')
    members = run('llvm-ar', 't', str(ARCHIVE)).decode().splitlines()
    if members.count('libp2p.o') != 1 or run('llvm-ar', 'p', str(ARCHIVE), 'libp2p.o') != (ROOT / OBJECT).read_bytes():
        raise ValueError('archive member missing, duplicated, or differs from object')
    obj_symbol, run_symbol = symbol(OBJECT), symbol(RUNNER)
    obj_vma, obj_text = section(OBJECT)
    run_vma, run_text = section(RUNNER)
    obj_bytes = obj_text[obj_symbol - obj_vma:obj_symbol - obj_vma + 52]
    linked = run_text[run_symbol - run_vma:run_symbol - run_vma + 52]
    if linked != expected or len(obj_bytes) != 52:
        raise ValueError('linked function differs from the model or object is truncated')
    relocs = run('llvm-objdump', '-r', str(OBJECT)).decode()
    in_text = False
    found = []
    for line in relocs.splitlines():
        heading = re.fullmatch(r'RELOCATION RECORDS FOR \[([^]]+)\]:', line)
        if heading:
            in_text = heading.group(1) == '.text'
            continue
        relocation = re.match(r'^([0-9a-fA-F]+)\s+(\S+)\s+(\S+)', line)
        if in_text and relocation and obj_symbol <= int(relocation.group(1), 16) < obj_symbol + 52:
            found.append((int(relocation.group(1), 16) - obj_symbol, relocation.group(2), relocation.group(3)))
    if [(off, typ) for off, typ, _ in found] != [(18, 'R_RISCV_BRANCH'), (34, 'R_RISCV_RVC_JUMP')]:
        raise ValueError(f'unexpected function relocations: {found}')
    symbols = run('llvm-nm', '-a', str(OBJECT)).decode().splitlines()
    for (_, _, name), target in zip(found, (36, 18)):
        matches = [m for line in symbols if (m := re.fullmatch(r'([0-9a-fA-F]+)\s+[tT]\s+' + re.escape(name), line))]
        if len(matches) != 1 or int(matches[0].group(1), 16) != obj_symbol + target:
            raise ValueError(f'relocation {name} has the wrong target')
    # Branch immediates are linker-owned; all instruction opcode/register bits remain fixed.
    for offset, width, mask in ((18, 4, 0x01fff07f), (34, 2, 0xe003)):
        a = int.from_bytes(obj_bytes[offset:offset + width], 'little')
        b = int.from_bytes(linked[offset:offset + width], 'little')
        if (a & mask) != (b & mask):
            raise ValueError(f'changed non-relocation instruction bits at {offset}')
    relocated = set(range(18, 22)) | set(range(34, 36))
    if any(obj_bytes[i] != linked[i] for i in range(52) if i not in relocated):
        raise ValueError('object bytes differ outside relocation fields')
    print('PASS linux-riscv64: archive and linked runner match the 52-byte model image')


if __name__ == '__main__':
    try:
        main()
    except (OSError, subprocess.CalledProcessError, ValueError) as error:
        print(f'FAIL: {error}', file=sys.stderr)
        sys.exit(1)
