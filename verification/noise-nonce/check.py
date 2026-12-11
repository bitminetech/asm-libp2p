#!/usr/bin/env python3
"""Replay the pinned nonce proof and match it to all seven linked runners."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile

NONCE = Path('verification/noise-nonce')
CHECKS = Path('tests/verification')
ETHLIB = (
    'EthLib.Base.ByteOrder', 'EthLib.Base.Bytes', 'EthLib.Base.Hex', 'EthLib.Base.Word32',
    'EthLib.Cryptography.ChaCha20Poly1305', 'EthLib.Cryptography.Hash.Padding',
    'EthLib.Cryptography.Hash.Sha256', 'EthLib.Cryptography.Hash.Hmac',
    'EthLib.Cryptography.Secp256k1.Errors', 'EthLib.Cryptography.X25519',
    'EthLib.Networking.Noise',
)
SETUPS = {
    'EthLib.Base.Bytes': ['Init', 'Compat.EthLibNoise'],
    'EthLib.Cryptography.X25519': [
        'Init', 'EthLib.Base.Bytes', 'EthLib.Base.ByteOrder', 'Compat.EthLibPowMod',
    ],
}
COMMON = ('Reference.NoiseNonce', 'Models.NoiseNonce', 'Proofs.NoiseNonce')
ARCHITECTURES = ('ARM64', 'X86_64', 'RISCV64')
MODULES = {
    'ARM64': ('Models.NoiseNonceARM64', 'Requirements.NoiseNonceARM64Equal',
              'Proofs.NoiseNonceARM64', 'Proofs.NoiseNonceARM64Concurrency'),
    'X86_64': ('Models.NoiseNonceX86_64', 'Requirements.NoiseNonceX86_64Equal',
               'Proofs.NoiseNonceX86_64', 'Proofs.NoiseNonceX86_64Concurrency'),
    'RISCV64': ('Models.NoiseNonceRISCV64', 'Proofs.NoiseNonceRISCV64',
                'Proofs.NoiseNonceRISCV64Fetch', 'Models.NoiseNonceRISCV64Boundary',
                'Proofs.NoiseNonceRISCV64Boundary', 'Proofs.NoiseNonceRISCV64Call',
                'Requirements.NoiseNonceRISCV64Equal'),
}
CALLEES = {
    'ARM64': ('retires_schedule', 'image_decode'),
    'X86_64': ('retires_schedule', 'image_decode'),
    'RISCV64': ('execution', 'ClosedReplay.schedule'),
}
TARGETS = ('linux-x86_64', 'linux-arm64', 'linux-riscv64', 'windows-x86_64',
           'windows-arm64', 'macos-x86_64', 'macos-arm64')


def output(command, **kwargs):
    return subprocess.check_output(command, text=True, **kwargs).strip()


def run(command, **kwargs):
    subprocess.run(command, check=True, **kwargs)


def git(repo, *command):
    return ['git', '-C', str(repo), *command]


def module_path(root, module, suffix='.lean'):
    return root.joinpath(*module.split('.')).with_suffix(suffix)


def validate_checkout(args):
    for repo, revision in ((args.candidate, args.commit), (args.trusted, args.revision)):
        if not re.fullmatch(r'[0-9a-f]{40}', revision) or output(git(repo, 'rev-parse', 'HEAD')) != revision:
            raise SystemExit(f'{repo}: wrong recorded revision')
    if args.trusted == args.candidate or args.trusted.is_relative_to(args.candidate):
        raise SystemExit('expected checkout must be separate')
    if args.trusted / NONCE / 'check.py' != Path(__file__).resolve():
        raise SystemExit('run the verifier from the pinned checkout')
    if output(git(args.trusted, 'status', '--porcelain', '--untracked-files=all')):
        raise SystemExit('expected checkout must be clean')
    fixed = ['.gitmodules', 'lean', 'lean-toolchain', 'lakefile.toml', 'lake-manifest.json',
             'platform', 'tests/runner', str(CHECKS), str(NONCE), 'docs/reference/noise.md', 'docs/models/noise-nonce.md',
             '.github/workflows/ci.yml']
    except_proofs = [f':(exclude)lean/Proofs/NoiseNonce{isa}Equal.lean' for isa in ARCHITECTURES]
    shared = runpy.run_path(str(args.trusted / CHECKS / "check-yamux-pinned.py"))
    shared["unchanged"](args.candidate, args.revision, args.commit, fixed + except_proofs)
    if (args.trusted / 'lean-toolchain').read_text().strip() != 'leanprover/lean4:v4.29.1':
        raise SystemExit('unexpected toolchain pin')


def check_vendor(root):
    source_root = root / 'lean/Imports'
    pins = dict((path, digest) for digest, path in re.findall(
        r'^([a-f0-9]{64})  (EthLib/[^\s]+\.lean)$', (source_root / 'NOISE-PIN.md').read_text(), re.M))
    paths = {str(module_path(Path(), module)) for module in ETHLIB}
    if set(pins) != paths or {str(p.relative_to(source_root)) for p in source_root.rglob('*.lean')} != paths:
        raise SystemExit('unexpected EthLib import closure')
    for path, digest in pins.items():
        if sha256((source_root / path).read_bytes()).hexdigest() != digest:
            raise SystemExit(f'pinned EthLib bytes differ for {path}')


def verify(args, root):
    validate_checkout(args)
    pinned = args.trusted / NONCE
    check_vendor(pinned)
    lean = Path(shutil.which('lean')).resolve()
    if not output([str(lean), '--version']).startswith('Lean (version 4.29.1,'):
        raise SystemExit('unexpected Lean binary')
    run(['lake', 'build', 'Proofs.VarintLengthARM64Concurrency',
         'Proofs.VarintLengthX86_64Concurrency', 'Proofs.VarintLengthRISCV64Concurrency',
         'Proofs.VarintLengthRISCV64Fetch', 'Proofs.Baseline'], cwd=args.trusted)
    baseline = output(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=args.trusted)
    image = output(args.docker + ['build', '--quiet', str(args.trusted / 'platform/linux')]).splitlines()[-1]
    if not re.fullmatch(r'sha256:[0-9a-f]{64}', image):
        raise SystemExit('unexpected sandbox image identity')
    sandbox = args.docker + ['run', '--rm', '--network', 'none', '--read-only', '--tmpfs', '/tmp:mode=1777',
                            '--user', f'{os.getuid()}:{os.getgid()}', '--cap-drop', 'ALL',
                            '--security-opt', 'no-new-privileges']
    modules = root / 'modules'
    # Lean resolves module prefixes at the first matching search root.
    # Give overlapping prefixes one directory containing pinned baseline
    # artifacts and the nonce artifacts compiled below from source.
    project_artifacts = args.trusted / '.lake/build/lib/lean'
    for prefix in ('Models', 'Proofs', 'Reference', 'Requirements', 'EthLib'):
        source = project_artifacts / prefix
        target = modules / prefix
        if source.is_dir():
            shutil.copytree(source, target, ignore=shutil.ignore_patterns('NoiseNonce*'))
    candidate_source = root / 'candidate'
    def lean_sandbox(root_mode='ro', output_dir=None):
        mounts = ['-w', str(root), '-v', f'{root}:{root}:{root_mode}',
                  '-v', f'{args.trusted}:{args.trusted}:ro',
                  '-v', f'{lean.parent.parent}:{lean.parent.parent}:ro']
        if output_dir is not None:
            mounts += ['-v', f'{output_dir}:{output_dir}:rw']
        return sandbox + mounts + [image, 'env', f'LEAN_PATH={modules}:{baseline}',
                                    f'PATH={lean.parent}:/usr/bin:/bin', str(lean), '--tstack=400000']

    work = lean_sandbox('rw')

    def compile_module(module, source_root, *, setup=None):
        source = module_path(source_root, module)
        artifact = module_path(modules, module, '.olean')
        artifact.parent.mkdir(parents=True, exist_ok=True)
        command = work + ['--root=' + str(source_root), '-DwarningAsError=true', '-o', str(artifact)]
        if setup:
            # The immutable sources use public module imports and implicit Init.
            # Supply the same header with the one proved compatibility import.
            file = root / 'setup.json'
            file.write_text(json.dumps({
                'name': module, 'isModule': True, 'importArts': {}, 'dynlibs': [], 'plugins': [],
                'options': {}, 'imports': [
                    {'module': name, 'importAll': False, 'isExported': True, 'isMeta': False}
                    for name in setup
                ],
            }))
            command += ['--setup=' + str(file)]
        run(command + [str(source)])

    for module in ('Compat.EthLibNoise', 'Compat.EthLibPowMod'):
        compile_module(module, pinned / 'lean')
    for module in ETHLIB:
        # Keep baseline-only imports, but remove every artifact variant of this
        # module before building it from the pinned Nonce EthLib revision.
        artifact = module_path(modules, module, '.olean')
        for existing in artifact.parent.glob(artifact.stem + '.*'):
            existing.unlink()
        compile_module(module, pinned / 'lean/Imports', setup=SETUPS.get(module))
    for module in (*COMMON, *(module for isa in ARCHITECTURES for module in MODULES[isa])):
        compile_module(module, args.trusted / 'lean')

    expected_roots = tuple(f'Requirements.NoiseNonce{isa}Equal' for isa in ARCHITECTURES)
    run(lean_sandbox() + ['--run', str(pinned / 'CheckExpectedImports.lean'), *expected_roots])

    for isa in ARCHITECTURES:
        proof = f'Proofs.NoiseNonce{isa}Equal'
        expected = f'Requirements.NoiseNonce{isa}Equal'
        namespace = f'Libp2p.NoiseNonce.{isa}'
        source = module_path(candidate_source, proof)
        source.parent.mkdir(parents=True, exist_ok=True)
        git_path = module_path(Path('lean'), proof)
        source.write_bytes(subprocess.check_output(git(args.candidate, 'show', f'{args.commit}:{git_path}')))
        # Candidate Lean can run elaboration commands. Mount the built
        # expected closure read-only and accept only the named proof object.
        candidate_objects = root / f'out-{isa}'
        candidate_objects.mkdir()
        proof_object = candidate_objects / source.with_suffix('.olean').name
        run(lean_sandbox(output_dir=candidate_objects) + [
            '--root=' + str(candidate_source), '-DwarningAsError=true', '-o', str(proof_object), str(source),
        ])
        if not proof_object.is_file() or proof_object.is_symlink():
            raise SystemExit(f'{isa}: missing candidate proof object')
        compiled = module_path(modules, proof, '.olean')
        shutil.copyfile(proof_object, compiled)
        theorem = f'{namespace}.equal'
        result = output(lean_sandbox() + ['--run', str(args.trusted / CHECKS / 'lean/CheckARM64Equal.lean'),
                               proof, expected, theorem, f'{namespace}.requirements',
                               'Libp2p.NoiseNonce.words_match_reference',
                               *(f'{namespace}.{name}' for name in CALLEES[isa])])
        print(next(line for line in result.splitlines() if line.startswith('AXIOMS PASS ')), flush=True)
        run(lean_sandbox() + ['--run', str(args.trusted / CHECKS / 'lean/ReplayPreliminary.lean'), proof, theorem])

    exported = json.loads(output(lean_sandbox() + ['--run', str(pinned / 'ExportBytes.lean')]))
    manifest = pinned / 'object-images.json'
    profiles = json.loads(manifest.read_text())['libp2p_ns_nonce']
    for isa, profile in profiles.items():
        words = profile['instructions'].split()
        expected = (bytes.fromhex(''.join(words)) if isa == 'x86_64' else
                    b''.join(int(w, 16).to_bytes(len(w) // 2, 'little') for w in words))
        if bytes(exported[isa]) != expected:
            raise SystemExit(f'{isa}: linked-byte manifest differs from the pinned Lean image')
        print(f'{isa}: MODEL-IMAGE PASS ({len(expected)} bytes)', flush=True)

    staging = root / 'artifacts'
    (staging / CHECKS).mkdir(parents=True)
    shutil.copyfile(manifest, staging / CHECKS / 'object-images.json')
    (staging / 'build').mkdir()
    command = sandbox + ['-w', '/artifacts', '-v', f'{staging}:/artifacts:ro',
                         '-v', f'{args.artifacts}:/artifacts/build:ro',
                         '-v', f'{args.trusted}:/trusted:ro', image, 'python3', '-I']
    for target in TARGETS:
        run(command + [str(Path('/trusted') / CHECKS / 'check-linked-images.py'), target])
    print(f'candidate {args.commit}\nexpected {args.revision}', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for argument in ('candidate', 'trusted', 'artifacts'):
        parser.add_argument(f'--{argument}', type=lambda value: Path(value).resolve(), required=True)
    parser.add_argument('--commit', required=True)
    parser.add_argument('--revision', required=True)
    parser.add_argument('--sudo-docker', action='store_true')
    args = parser.parse_args()
    args.docker = ['sudo', '-n', 'docker'] if args.sudo_docker else ['docker']
    with tempfile.TemporaryDirectory(prefix='noise-nonce-') as temp:
        verify(args, Path(temp))


if __name__ == '__main__':
    main()
