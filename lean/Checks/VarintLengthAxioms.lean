import Proofs.VarintLength
import Proofs.VarintLengthX86_64
import Proofs.VarintLengthARM64
import Proofs.VarintLengthRISCV64

#print axioms Libp2p.VarintLength.reference_eq_lengthAux
#print axioms Libp2p.VarintLength.reference_pos
#print axioms Libp2p.VarintLength.X86_64.image_decode
#print axioms Libp2p.VarintLength.X86_64.load_effect
#print axioms Libp2p.VarintLength.X86_64.initialize_effect
#print axioms Libp2p.VarintLength.X86_64.compare_effect
#print axioms Libp2p.VarintLength.X86_64.branch_effect
#print axioms Libp2p.VarintLength.X86_64.shift_effect
#print axioms Libp2p.VarintLength.X86_64.increment_effect
#print axioms Libp2p.VarintLength.X86_64.jump_effect
#print axioms Libp2p.VarintLength.X86_64.store_effect
#print axioms Libp2p.VarintLength.X86_64.zero_effect
#print axioms Libp2p.VarintLength.X86_64.return_effect

#print axioms Libp2p.VarintLength.ARM64.write64_outside
#print axioms Libp2p.VarintLength.ARM64.image_after_write64
#print axioms Libp2p.VarintLength.ARM64.iteration_register
#print axioms Libp2p.VarintLength.ARM64.finish_register
#print axioms Libp2p.VarintLength.ARM64.runLoop_register
#print axioms Libp2p.VarintLength.ARM64.invoke_register
#print axioms Libp2p.VarintLength.ARM64.step_deterministic
#print axioms Libp2p.VarintLength.ARM64.stepsN_deterministic
#print axioms Libp2p.VarintLength.ARM64.invoke_refinement_deterministic
#print axioms Libp2p.VarintLength.ARM64.StepsN.toSteps
#print axioms Libp2p.VarintLength.ARM64.StepsN.trans
#print axioms Libp2p.VarintLength.ARM64.runLoop_steps_bound
#print axioms Libp2p.VarintLength.ARM64.invoke_steps_bound
#print axioms Libp2p.VarintLength.ARM64.invoke_refinement_bounded
#print axioms Libp2p.VarintLength.ARM64.steps_trans
#print axioms Libp2p.VarintLength.ARM64.runLoop_steps
#print axioms Libp2p.VarintLength.ARM64.invoke_steps
#print axioms Libp2p.VarintLength.ARM64.invoke_refinement_frame
#print axioms Libp2p.VarintLength.ARM64.invoke_refinement
#print axioms Libp2p.VarintLength.ARM64.finish_steps
#print axioms Libp2p.VarintLength.ARM64.iteration_steps
#print axioms Libp2p.VarintLength.ARM64.entry_steps
#print axioms Libp2p.VarintLength.ARM64.step_instruction
#print axioms Libp2p.VarintLength.ARM64.fetch_instruction
#print axioms Libp2p.VarintLength.ARM64.image_decode
#print axioms Libp2p.VarintLength.ARM64.load_effect
#print axioms Libp2p.VarintLength.ARM64.shift_effect
#print axioms Libp2p.VarintLength.ARM64.store_effect
#print axioms Libp2p.VarintLength.ARM64.initialize_effect
#print axioms Libp2p.VarintLength.ARM64.zero_effect
#print axioms Libp2p.VarintLength.ARM64.return_effect
#print axioms Libp2p.VarintLength.ARM64.compare_carry
#print axioms Libp2p.VarintLength.ARM64.compare_effect
#print axioms Libp2p.VarintLength.ARM64.branch_effect
#print axioms Libp2p.VarintLength.ARM64.increment_effect
#print axioms Libp2p.VarintLength.ARM64.jump_effect
#print axioms Libp2p.VarintLength.ARM64.iteration_effect
#print axioms Libp2p.VarintLength.ARM64.finish_effect
#print axioms Libp2p.VarintLength.ARM64.runLoop_effect
#print axioms Libp2p.VarintLength.ARM64.invoke_effect
#print axioms Libp2p.VarintLength.ARM64.loopInstructionCount_bound
#print axioms Libp2p.VarintLength.ARM64.invoke_instruction_bound
#print axioms Libp2p.VarintLength.X86_64.iteration_effect
#print axioms Libp2p.VarintLength.X86_64.finish_effect
#print axioms Libp2p.VarintLength.X86_64.runLoop_effect
#print axioms Libp2p.VarintLength.X86_64.invoke_effect
#print axioms Libp2p.VarintLength.X86_64.writeN_outside
#print axioms Libp2p.VarintLength.X86_64.stableReturn_of_disjoint
#print axioms Libp2p.VarintLength.X86_64.invoke_effect_disjoint

#print axioms Libp2p.VarintLength.RISCV64.image_bytes
#print axioms Libp2p.VarintLength.RISCV64.decoded_at
#print axioms Libp2p.VarintLength.RISCV64.scalar_at
#print axioms Libp2p.VarintLength.RISCV64.decode_linked
#print axioms Libp2p.VarintLength.RISCV64.compressed_expansion
