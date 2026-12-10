#!/usr/bin/env python3
"""Build the Mplex reference from the pinned, unchanged EthLib source bytes."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[2]
IMPORTS = ROOT / 'verification/mplex-header/lean/Imports'
VARINT = ROOT / 'lean/Imports/ethlib'
ALIAS = ROOT / 'verification/noise-nonce/lean'
MODULES = (
    ('EthLib.Base.Bytes', '2dfdb04016ba5e7516e3740e99ff9f2238c572e3df3896c851376bf35481984b'),
    ('EthLib.Base.ByteOrder', '79237e22bd0686015131334e403955e5b2e178dd89d391cb20aeede85fd92cfd'),
    ('EthLib.Networking.Encoding.ByteReader', '194c3fedfeb3ea122144e086bd7e8e87ea1d8d7be6f28ea4fb6584811328f18f'),
    ('EthLib.Networking.Libp2p.Mplex', '7278fe7f4447dde0d62cd83e9bf0a25c4723f579885909f7010f4b6455b5aa6d'),
)


def module_file(root, module, suffix):
    return root.joinpath(*module.split('.')).with_suffix(suffix)


def build(lean, output, baseline):
    output.mkdir(exist_ok=False, parents=True)
    for name in ('Models', 'Proofs', 'Reference', 'Equal', 'Requirements'):
        shutil.copytree(baseline / name, output / name, ignore=shutil.ignore_patterns('MplexHeader*'))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(output), str(baseline), os.environ.get('LEAN_PATH', ''))))

    def compile_module(module, src_dir, setup=None):
        source = module_file(src_dir, module, '.lean')
        artifact = module_file(output, module, '.olean')
        artifact.parent.mkdir(parents=True, exist_ok=True)
        cmd = [lean, '--tstack=400000', '-DwarningAsError=true', f'--root={src_dir}', '-o', str(artifact)]
        if setup is not None:
            cmd.append(f'--setup={setup}')
        subprocess.run(cmd + [str(source)], env=env, check=True)

    compile_module('Compat.EthLibNoise', ALIAS)
    for module in ('EthLib.Networking.Encoding.Varint', 'EthLib.Networking.Encoding.Uvarint'):
        compile_module(module, VARINT)

    for module, expected_digest in MODULES:
        source = module_file(IMPORTS, module, '.lean')
        raw = source.read_bytes()
        if sha256(raw).hexdigest() != expected_digest:
            raise ValueError(f'Pinned reference hash differs for {module}')
        setup = None
        if module == 'EthLib.Base.Bytes':
            header = re.match(rb'module\r?\n(?:\r?\n)*', raw)
            if header is None or re.search(rb'^\s*(?:public |private )?import ', raw, re.M):
                raise ValueError('Unexpected import header in pinned EthLib.Base.Bytes')
            setup = output / 'EthLib.Base.Bytes.setup.json'
            setup.write_text(json.dumps({
                'name': module, 'isModule': True, 'importArts': {}, 'dynlibs': [], 'plugins': [],
                'options': {}, 'imports': [
                    {'module': name, 'importAll': False, 'isExported': True, 'isMeta': False}
                    for name in ('Init', 'Compat.EthLibNoise')
                ],
            }, sort_keys=True) + '\n')
        compile_module(module, IMPORTS, setup)
    compile_module('Reference.MplexHeader', ROOT / 'lean')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', default='lean')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--baseline', type=Path, default=ROOT / '.lake/build/lib/lean')
    args = parser.parse_args()
    build(args.lean, args.output.resolve(), args.baseline.resolve())


if __name__ == '__main__':
    main()
