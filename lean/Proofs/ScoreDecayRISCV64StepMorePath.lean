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


theorem stepMore (e : Boundary c p s) (i j : Nat) : Progress c p s (.more i j) := by
  intro ok t w initial
  obtain ⟨f,pc,sp,cur⟩ := initial
  obtain ⟨k9,k18,k19,k22,k20,k21⟩ := cur
  have l45 : Live c p s t 45 := f.live e pc
  let m45 := t
  have src45 : m45.regs.get? .x20 = some (c.state+word (topic c.q j)) := by
    simp (disch := decide) only [m45,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  have ex45 := Observed.RISCV64.execute_addi (prepared c.base 45 m45) _ (.Regidx 20) (.Regidx 20) 456 _
    (reg20 _ _ ((prepare_read (by decide)).trans src45)) (put20 _ _)
  let m46 := advanceRegister c.base 45 m45 .x20 (c.state+word (topic c.q j)+456)
  obtain ⟨h45,l46⟩ := l45.writeReg (j:=46) e .x20 (c.state+word (topic c.q j)+456) rfl (by decide) rfl ex45
  have r45 : Recorded c (event c.base 45) m45 m46 := h45.recorded rfl
  have src46 : m46.regs.get? .x22 = some (c.state+word (row c.q i j)) := by
    simp (disch := decide) only [m46,m45,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  have ex46 := Observed.RISCV64.execute_addi (prepared c.base 46 m46) _ (.Regidx 22) (.Regidx 22) 64 _
    (reg22 _ _ ((prepare_read (by decide)).trans src46)) (put22 _ _)
  let m47 := advanceRegister c.base 46 m46 .x22 (c.state+word (row c.q i j)+64)
  obtain ⟨h46,l47⟩ := l46.writeReg (j:=47) e .x22 (c.state+word (row c.q i j)+64) rfl (by decide) rfl ex46
  have r46 : Recorded c (event c.base 46) m46 m47 := h46.recorded rfl
  have src47 : m47.regs.get? .x21 = some (word (c.q.topicCount - j)) := by
    simp (disch := decide) only [m47,m46,m45,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  have ex47 := Observed.RISCV64.execute_addi (prepared c.base 47 m47) _ (.Regidx 21) (.Regidx 21) 4095 _
    (reg21 _ _ ((prepare_read (by decide)).trans src47)) (put21 _ _)
  let m48 := advanceRegister c.base 47 m47 .x21 (word (c.q.topicCount - j)+(4095#12).signExtend 64)
  obtain ⟨h47,l48⟩ := l47.writeReg (j:=48) e .x21 (word (c.q.topicCount - j)+(4095#12).signExtend 64) rfl (by decide) rfl ex47
  have r47 : Recorded c (event c.base 47) m47 m48 := h47.recorded rfl
  let m49 := redirect c.base 48 21 m48
  obtain ⟨h48,l49⟩ := jump48 e l48
  have r48 : Recorded c (event c.base 48) m48 m49 := h48.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.q (.more i j)) m49 :=
    r45 (r46 (r47 (r48 (.done _))))
  refine ⟨m49,⟨m49,seg,rfl⟩,f.same l49.stable rfl,l49.pc,?_,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · simp (disch := decide) only [m49,m48,m47,m46,m45,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m49,m48,m47,m46,m45,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m49,m48,m47,m46,m45,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m49,m48,m47,m46,m45,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m49,m48,m47,m46,m45,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero,advanceRow] <;> rfl
  · simp (disch := decide) only [m49,m48,m47,m46,m45,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero,advanceTopic] <;> rfl
  · simp (disch := decide) only [m49,m48,m47,m46,m45,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero,previous (show j < c.q.topicCount from ok.2)] <;> rfl

end Libp2p.ScoreDecay.RISCV64
