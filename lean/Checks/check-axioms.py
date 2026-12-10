#!/usr/bin/env python3
"""Audit exactly the listed preliminary lemmas; this does not establish equal."""
import re
import subprocess
import sys

expected = {
    'Libp2p.VarintLength.reference_eq_lengthAux',
    'Libp2p.VarintLength.reference_pos',
    *(f'Libp2p.VarintLength.RISCV64.{name}' for name in (
        'image_bytes', 'decoded_at', 'scalar_at', 'decode_linked', 'compressed_expansion', 'fetch_site', 'input_vmem_from_RAM', 'load_from_RAM', 'virtualWordWrite', 'output_vmem_from_RAM', 'store_from_RAM', 'fetched_step', 'write_step', 'branch_fetched', 'back_fetched', 'return_fetched', 'store_fetched', 'load_fetched', 'zero_fetched', 'initialize_fetched', 'threshold_fetched', 'shift_fetched', 'increment_fetched', 'Replay.trans', 'execute_scalar_of_site', 'retire_site',
        'execute_initialize', 'execute_threshold', 'execute_zero', 'execute_load', 'execute_store', 'execute_branch', 'execute_relative_jump', 'execute_back', 'execute_return', 'execute_shift', 'execute_increment')),
    *(f'Libp2p.VarintLength.ARM64.{name}' for name in (
        'image_decode', 'fetch_instruction', 'step_instruction', 'entry_steps', 'iteration_steps', 'finish_steps', 'iteration_register', 'finish_register', 'runLoop_register', 'invoke_register', 'step_deterministic', 'stepsN_deterministic', 'steps_trans', 'StepsN.toSteps', 'StepsN.trans', 'runLoop_steps', 'runLoop_steps_bound', 'invoke_steps', 'invoke_steps_bound', 'invoke_refinement', 'invoke_refinement_frame', 'invoke_refinement_bounded', 'invoke_refinement_deterministic', 'write64_outside', 'image_after_write64', 'load_effect', 'shift_effect', 'store_effect',
        'initialize_effect', 'zero_effect', 'return_effect', 'compare_carry',
        'compare_effect', 'branch_effect', 'increment_effect', 'jump_effect', 'iteration_effect',
        'finish_effect', 'runLoop_effect', 'invoke_effect', 'loopInstructionCount_bound',
        'invoke_instruction_bound')),
    *(f'Libp2p.VarintLength.X86_64.{name}' for name in (
        'image_decode', 'load_effect', 'initialize_effect', 'compare_effect',
        'branch_effect', 'shift_effect', 'increment_effect', 'jump_effect',
        'store_effect', 'zero_effect', 'return_effect', 'iteration_effect',
        'finish_effect', 'runLoop_effect', 'invoke_effect', 'writeN_outside',
        'stableReturn_of_disjoint', 'invoke_effect_disjoint')),
}
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
run = subprocess.run(['lake', 'env', 'lean', 'lean/Checks/VarintLengthAxioms.lean'],
                     text=True, capture_output=True, check=True)
print(run.stdout, end='')
if run.stderr:
    print(run.stderr, file=sys.stderr, end='')
seen = set()
for line in run.stdout.splitlines():
    match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
    if not match or match.group(1) not in expected or match.group(1) in seen:
        raise SystemExit(f'unexpected axiom-audit output: {line}')
    seen.add(match.group(1))
    axioms = set(match.group(2).split(', ')) if match.group(2) else set()
    if axioms - allowed:
        raise SystemExit(f'unapproved axioms: {axioms - allowed}')
if seen != expected:
    raise SystemExit(f'missing axiom results: {expected - seen}')
