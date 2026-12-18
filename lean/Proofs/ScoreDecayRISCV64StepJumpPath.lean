import Proofs.ScoreDecayRISCV64Carry
noncomputable section
namespace Libp2p.ScoreDecay.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte)
variable {v w : Store} {m n : Machine}


theorem stepJump (e : Boundary c p s) (i : Nat) : Progress c p s (.jump i) := by
  intro ok t w initial
  obtain ⟨f,pc,sp,cur⟩ := initial
  obtain ⟨k9,k18,k19,k22⟩ := cur
  have l53 : Live c p s t 53 := f.live e pc
  let m53 := t
  let m54 := redirect c.base 53 57 m53
  obtain ⟨h53,l54⟩ := jump53 e l53
  have r53 : Recorded c (event c.base 53) m53 m54 := h53.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.q (.jump i)) m54 :=
    r53 (.done _)
  refine ⟨m54,⟨m54,seg,rfl⟩,f.same l54.stable rfl,l54.pc,?_,?_ ,?_ ,?_ ,?_ ⟩
  · simp (disch := decide) only [m54,m53,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m54,m53,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m54,m53,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m54,m53,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m54,m53,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl

end Libp2p.ScoreDecay.RISCV64
