#!/usr/bin/env python3
"""Audit selected preliminary lemmas; this does not establish equal."""
import re
import subprocess
import sys

EXPECTED = {
    'Libp2p.VarintPut.machineBytes_eq_reference',
    'Libp2p.VarintPut.reference_length_le',
    'Libp2p.VarintPut.ARM64.actual_execution_reference',
    'Libp2p.VarintPut.ARM64.eval_zero_output_patch',
    'Libp2p.VarintPut.ARM64.eval_store_byte_patch',
    'Libp2p.VarintPut.ARM64.eval_store_length_patch',
    'Libp2p.VarintPut.ARM64.retires_schedule',
    'Libp2p.VarintPut.ARM64.actual_observed_reference',
    'Libp2p.VarintPut.ARM64.actual_scheduled_reference',
    'Libp2p.VarintPut.ARM64.actual_first_return_output',
    'Libp2p.VarintPut.ARM64.retires_schedule_first_return',
    'Libp2p.VarintPut.ARM64.FirstReturnSchedule.preserves_reg',
    'Libp2p.VarintPut.X86_64.image_decode',
    'Libp2p.VarintPut.X86_64.encoded_extents',
    'Libp2p.VarintPut.X86_64.actual_scheduled_reference',
    'Libp2p.VarintPut.X86_64.replay_schedule',
    'Libp2p.VarintPut.X86_64.resultMemory_output',
    'Libp2p.VarintPut.X86_64.actual_trace_reference',
    'Libp2p.VarintPut.X86_64.actual_trace_reference_frame',
    'Libp2p.VarintPut.X86_64.invocation_preserved',
    'Libp2p.VarintPut.X86_64.output_memory_frame',
    'Libp2p.VarintPut.RISCV64.execute_load',
    'Libp2p.VarintPut.RISCV64.execute_shift',
    'Libp2p.VarintPut.RISCV64.execute_threshold',
    'Libp2p.VarintPut.RISCV64.execute_zero',
    'Libp2p.VarintPut.RISCV64.execute_increment',
    'Libp2p.VarintPut.RISCV64.execute_continued_byte',
    'Libp2p.VarintPut.RISCV64.execute_store',
    'Libp2p.VarintPut.RISCV64.execute_store_byte',
    'Libp2p.VarintPut.RISCV64.execute_clear',
    'Libp2p.VarintPut.RISCV64.execute_branch',
    'Libp2p.VarintPut.RISCV64.execute_relative_jump',
    'Libp2p.VarintPut.RISCV64.execute_return',
    'Libp2p.VarintPut.RISCV64.execute_cursor',
    'Libp2p.VarintPut.RISCV64.execute_subtract',
    'Libp2p.VarintPut.RISCV64.execute_subtract_prefix',
    'Libp2p.VarintPut.RISCV64.retire_site',
    'Libp2p.VarintPut.RISCV64.execute_load_from_RAM',
    'Libp2p.VarintPut.RISCV64.execute_store_from_RAM',
    'Libp2p.VarintPut.RISCV64.execute_clear_from_RAM',
    'Libp2p.VarintPut.RISCV64.Frame.patchWord',
    'Libp2p.VarintPut.RISCV64.Frame.clear_first',
    'Libp2p.VarintPut.RISCV64.Frame.clear_second',
    'Libp2p.VarintPut.RISCV64.Frame.store_continued',
    'Libp2p.VarintPut.RISCV64.Frame.store_terminal',
    'Libp2p.VarintPut.RISCV64.Frame.store_length',
    'Libp2p.VarintPut.RISCV64.Frame.load_input',
    'Libp2p.VarintPut.RISCV64.Frame.threshold',
    'Libp2p.VarintPut.RISCV64.Frame.zero',
    'Libp2p.VarintPut.RISCV64.Frame.cursor',
    'Libp2p.VarintPut.RISCV64.Frame.continue_byte',
    'Libp2p.VarintPut.RISCV64.Frame.shift',
    'Libp2p.VarintPut.RISCV64.Frame.increment_continued',
    'Libp2p.VarintPut.RISCV64.Frame.increment_terminal',
    'Libp2p.VarintPut.RISCV64.Frame.subtract',
    'Libp2p.VarintPut.RISCV64.Frame.subtract_prefix',
    'Libp2p.VarintPut.RISCV64.Frame.branch',
    'Libp2p.VarintPut.RISCV64.Frame.loop_jump',
    'Libp2p.VarintPut.RISCV64.Frame.return_',
    'Libp2p.VarintPut.RISCV64.Frame.setup',
    'Libp2p.VarintPut.RISCV64.Frame.continued_iteration',
    'Libp2p.VarintPut.RISCV64.patchOutput_view_index',
    'Libp2p.VarintPut.RISCV64.actual_trace_virtual_bytes',
    'Libp2p.VarintPut.RISCV64.actual_virtual_bytes',
    'Libp2p.VarintPut.RISCV64.actual_virtual_output',
    'Libp2p.VarintPut.RISCV64.actual_fixed_output',
    'Libp2p.VarintPut.RISCV64.actual_execution_reference_closed',
    'Libp2p.VarintPut.RISCV64.ClosedReplay.schedule_first_return',
    'Libp2p.VarintPut.RISCV64.actual_scheduled_fixed_output',
    'Libp2p.VarintPut.RISCV64.ClosedReplay.schedule',
    'Libp2p.VarintPut.RISCV64.load_peer',
    'Libp2p.VarintPut.RISCV64.cursor_peer',
    'Libp2p.VarintPut.RISCV64.threshold_peer',
    'Libp2p.VarintPut.RISCV64.zero_peer',
    'Libp2p.VarintPut.RISCV64.continue_byte_peer',
    'Libp2p.VarintPut.RISCV64.shift_peer',
    'Libp2p.VarintPut.RISCV64.increment_continued_peer',
    'Libp2p.VarintPut.RISCV64.increment_terminal_peer',
    'Libp2p.VarintPut.RISCV64.subtract_peer',
    'Libp2p.VarintPut.RISCV64.subtract_prefix_peer',
    'Libp2p.VarintPut.RISCV64.return_peer',
    'Libp2p.VarintPut.RISCV64.branch_peer',
    'Libp2p.VarintPut.RISCV64.jump_peer',
    'Libp2p.VarintPut.RISCV64.store_continued_peer',
    'Libp2p.VarintPut.RISCV64.store_terminal_peer',
    'Libp2p.VarintPut.RISCV64.store_length_peer',
    'Libp2p.VarintPut.RISCV64.clear_first_peer',
    'Libp2p.VarintPut.RISCV64.clear_second_peer',
    'Libp2p.VarintPut.RISCV64.actual_execution_reference',
    'Libp2p.VarintPut.RISCV64.actual_trace_reference',
    'Libp2p.VarintPut.RISCV64.fetch_site',
    'Libp2p.VarintPut.RISCV64.fetched_step',
    'Libp2p.VarintPut.RISCV64.execute_store_byte_from_RAM',
}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
run = subprocess.run(['lake', 'env', 'lean', 'lean/Checks/VarintPutAxioms.lean'],
                     text=True, capture_output=True, check=True)
print(run.stdout, end='')
if run.stderr:
    print(run.stderr, file=sys.stderr, end='')
seen = set()
for line in run.stdout.splitlines():
    match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
    if not match or match.group(1) not in EXPECTED or match.group(1) in seen:
        raise SystemExit(f'unexpected axiom-audit output: {line}')
    seen.add(match.group(1))
    axioms = set(match.group(2).split(', ')) if match.group(2) else set()
    if axioms - ALLOWED:
        raise SystemExit(f'unapproved axioms: {axioms - ALLOWED}')
if seen != EXPECTED:
    raise SystemExit(f'missing axiom results: {EXPECTED - seen}')
