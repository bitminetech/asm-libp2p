import Proofs.YamuxHeaderARM64Equal
import Proofs.YamuxHeaderRISCV64Equal
import Proofs.YamuxHeaderX86_64Equal

#print axioms Libp2p.YamuxHeader.frame_encode_words
#print axioms Libp2p.YamuxHeader.ARM64.equal
#print axioms Libp2p.YamuxHeader.RISCV64.equal
#print axioms Libp2p.YamuxHeader.X86_64.equal

#print axioms Libp2p.YamuxHeader.ARM64.invocation_concurrent_refines
#print axioms Libp2p.YamuxHeader.ARM64.executeCall_ambient
#print axioms Libp2p.YamuxHeader.ARM64.callTrace_public
#print axioms Libp2p.YamuxHeader.ARM64.instructions_timingSafe
#print axioms Libp2p.YamuxHeader.ARM64.invocation_disjoint_schedule
#print axioms Libp2p.YamuxHeader.ARM64.trace_eq
#print axioms Libp2p.YamuxHeader.ARM64.invocation_refines
#print axioms Libp2p.YamuxHeader.ARM64.executeCall_preserves_register
#print axioms Libp2p.YamuxHeader.ARM64.executeCall_auxiliary_state
#print axioms Libp2p.YamuxHeader.X86_64.instructions_timingAllowed
#print axioms Libp2p.YamuxHeader.X86_64.fixed_retirement_count
#print axioms Libp2p.YamuxHeader.X86_64.invocation_concurrent_refines
#print axioms Libp2p.YamuxHeader.X86_64.invocation_one_peer_refines
#print axioms Libp2p.YamuxHeader.X86_64.candidate_data_addresses_public
#print axioms Libp2p.YamuxHeader.X86_64.public_instruction_addresses
#print axioms Libp2p.YamuxHeader.X86_64.every_live_invocation_refines
#print axioms Libp2p.YamuxHeader.X86_64.live_invocation_frame
#print axioms Libp2p.YamuxHeader.X86_64.live_invocation_refines
#print axioms Libp2p.YamuxHeader.X86_64.indexed_invocation_refines_disjoint
#print axioms Libp2p.YamuxHeader.X86_64.indexed_callee_saved
#print axioms Libp2p.YamuxHeader.X86_64.indexed_memory_frame
#print axioms Libp2p.YamuxHeader.RISCV64.interleaving_first_return
#print axioms Libp2p.YamuxHeader.RISCV64.instructions_timingAllowed
#print axioms Libp2p.YamuxHeader.RISCV64.fixed_retirement_count
#print axioms Libp2p.YamuxHeader.RISCV64.invocation_concurrent_refines
#print axioms Libp2p.YamuxHeader.RISCV64.invocation_one_peer_refines
#print axioms Libp2p.YamuxHeader.RISCV64.load_0_peer
#print axioms Libp2p.YamuxHeader.RISCV64.shift_6_peer
#print axioms Libp2p.YamuxHeader.RISCV64.store_22_peer
#print axioms Libp2p.YamuxHeader.RISCV64.return_peer
#print axioms Libp2p.YamuxHeader.RISCV64.invocation_refines
#print axioms Libp2p.YamuxHeader.RISCV64.expectedBytes_eq_reference
#print axioms Libp2p.YamuxHeader.RISCV64.decode_image_profile
#print axioms Libp2p.YamuxHeader.RISCV64.fetch_site
#print axioms Libp2p.YamuxHeader.RISCV64.return_fetched
#print axioms Libp2p.YamuxHeader.RISCV64.input_vmem_from_RAM_10
#print axioms Libp2p.YamuxHeader.RISCV64.load_from_RAM_0
#print axioms Libp2p.YamuxHeader.RISCV64.output_vmem_from_RAM
#print axioms Libp2p.YamuxHeader.RISCV64.store_from_RAM_22
