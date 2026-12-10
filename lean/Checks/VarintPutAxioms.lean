import Proofs.VarintPutARM64Concurrency
import Proofs.VarintPutRISCV64Output
import Proofs.VarintPutX86_64

#print axioms Libp2p.VarintPut.machineBytes_eq_reference
#print axioms Libp2p.VarintPut.reference_length_le
#print axioms Libp2p.VarintPut.ARM64.actual_execution_reference
#print axioms Libp2p.VarintPut.X86_64.actual_trace_reference
#print axioms Libp2p.VarintPut.X86_64.invocation_preserved
#print axioms Libp2p.VarintPut.X86_64.output_memory_frame
#print axioms Libp2p.VarintPut.RISCV64.execute_load
#print axioms Libp2p.VarintPut.RISCV64.execute_shift
#print axioms Libp2p.VarintPut.RISCV64.execute_threshold
#print axioms Libp2p.VarintPut.RISCV64.execute_zero
#print axioms Libp2p.VarintPut.RISCV64.execute_increment
#print axioms Libp2p.VarintPut.RISCV64.execute_continued_byte
#print axioms Libp2p.VarintPut.RISCV64.execute_store
#print axioms Libp2p.VarintPut.RISCV64.execute_store_byte
#print axioms Libp2p.VarintPut.RISCV64.execute_clear
#print axioms Libp2p.VarintPut.RISCV64.execute_branch
#print axioms Libp2p.VarintPut.RISCV64.execute_relative_jump
#print axioms Libp2p.VarintPut.RISCV64.execute_return
#print axioms Libp2p.VarintPut.RISCV64.execute_cursor
#print axioms Libp2p.VarintPut.RISCV64.execute_subtract
#print axioms Libp2p.VarintPut.RISCV64.execute_subtract_prefix
#print axioms Libp2p.VarintPut.RISCV64.retire_site
#print axioms Libp2p.VarintPut.X86_64.actual_trace_reference_frame
#print axioms Libp2p.VarintPut.RISCV64.execute_load_from_RAM
#print axioms Libp2p.VarintPut.RISCV64.execute_store_from_RAM
#print axioms Libp2p.VarintPut.RISCV64.execute_clear_from_RAM
#print axioms Libp2p.VarintPut.RISCV64.execute_store_byte_from_RAM
#print axioms Libp2p.VarintPut.ARM64.eval_zero_output_patch
#print axioms Libp2p.VarintPut.ARM64.eval_store_byte_patch
#print axioms Libp2p.VarintPut.ARM64.eval_store_length_patch
#print axioms Libp2p.VarintPut.ARM64.retires_schedule
#print axioms Libp2p.VarintPut.RISCV64.Frame.patchWord
#print axioms Libp2p.VarintPut.RISCV64.fetch_site
#print axioms Libp2p.VarintPut.RISCV64.fetched_step
#print axioms Libp2p.VarintPut.RISCV64.Frame.clear_first
#print axioms Libp2p.VarintPut.RISCV64.Frame.clear_second
#print axioms Libp2p.VarintPut.RISCV64.Frame.store_continued
#print axioms Libp2p.VarintPut.RISCV64.Frame.store_terminal
#print axioms Libp2p.VarintPut.RISCV64.Frame.store_length
#print axioms Libp2p.VarintPut.RISCV64.Frame.load_input
#print axioms Libp2p.VarintPut.RISCV64.Frame.threshold
#print axioms Libp2p.VarintPut.RISCV64.Frame.zero
#print axioms Libp2p.VarintPut.RISCV64.Frame.cursor
#print axioms Libp2p.VarintPut.RISCV64.Frame.continue_byte
#print axioms Libp2p.VarintPut.RISCV64.Frame.shift
#print axioms Libp2p.VarintPut.RISCV64.Frame.increment_continued
#print axioms Libp2p.VarintPut.RISCV64.Frame.increment_terminal
#print axioms Libp2p.VarintPut.RISCV64.Frame.subtract
#print axioms Libp2p.VarintPut.RISCV64.Frame.subtract_prefix
#print axioms Libp2p.VarintPut.RISCV64.Frame.branch
#print axioms Libp2p.VarintPut.RISCV64.Frame.loop_jump
#print axioms Libp2p.VarintPut.RISCV64.Frame.return_
#print axioms Libp2p.VarintPut.RISCV64.Frame.setup
#print axioms Libp2p.VarintPut.RISCV64.Frame.continued_iteration
#print axioms Libp2p.VarintPut.RISCV64.actual_execution_reference
#print axioms Libp2p.VarintPut.RISCV64.actual_trace_reference

#print axioms Libp2p.VarintPut.ARM64.actual_observed_reference
#print axioms Libp2p.VarintPut.ARM64.actual_scheduled_reference

#print axioms Libp2p.VarintPut.RISCV64.patchOutput_view_index
#print axioms Libp2p.VarintPut.RISCV64.actual_trace_virtual_bytes
#print axioms Libp2p.VarintPut.RISCV64.actual_virtual_bytes
#print axioms Libp2p.VarintPut.RISCV64.actual_virtual_output
