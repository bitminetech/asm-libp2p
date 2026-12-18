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


theorem stepBump (e : Boundary c p s) (i : Nat) : Progress c p s (.bump i) := by
  intro ok t w initial
  obtain ⟨f,pc,sp,cur⟩ := initial
  obtain ⟨k9,k18,k19,k22⟩ := cur
  have l57 : Live c p s t 57 := f.live e pc
  let m57 := t
  have src57 : m57.regs.get? .x18 = some (c.state+word (peer c.q i)) := by
    simp (disch := decide) only [m57,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  have ex57 := Observed.RISCV64.execute_addi (prepared c.base 57 m57) _ (.Regidx 18) (.Regidx 18) 184 _
    (reg18 _ _ ((prepare_read (by decide)).trans src57)) (put18 _ _)
  let m58 := advanceRegister c.base 57 m57 .x18 (c.state+word (peer c.q i)+184)
  obtain ⟨h57,l58⟩ := l57.writeReg (j:=58) e .x18 (c.state+word (peer c.q i)+184) rfl (by decide) rfl ex57
  have r57 : Recorded c (event c.base 57) m57 m58 := h57.recorded rfl
  have src58 : m58.regs.get? .x19 = some (word (c.q.peerCount - i)) := by
    simp (disch := decide) only [m58,m57,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  have ex58 := Observed.RISCV64.execute_addi (prepared c.base 58 m58) _ (.Regidx 19) (.Regidx 19) 4095 _
    (reg19 _ _ ((prepare_read (by decide)).trans src58)) (put19 _ _)
  let m59 := advanceRegister c.base 58 m58 .x19 (word (c.q.peerCount - i)+(4095#12).signExtend 64)
  obtain ⟨h58,l59⟩ := l58.writeReg (j:=59) e .x19 (word (c.q.peerCount - i)+(4095#12).signExtend 64) rfl (by decide) rfl ex58
  have r58 : Recorded c (event c.base 58) m58 m59 := h58.recorded rfl
  let m60 := redirect c.base 59 14 m59
  obtain ⟨h59,l60⟩ := jump59 e l59
  have r59 : Recorded c (event c.base 59) m59 m60 := h59.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.q (.bump i)) m60 :=
    r57 (r58 (r59 (.done _)))
  refine ⟨m60,⟨m60,seg,rfl⟩,f.same l60.stable rfl,l60.pc,?_,?_ ,?_ ,?_ ,?_ ⟩
  · simp (disch := decide) only [m60,m59,m58,m57,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m60,m59,m58,m57,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m60,m59,m58,m57,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero,advancePeer] <;> rfl
  · simp (disch := decide) only [m60,m59,m58,m57,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero,previous (show i < c.q.peerCount from ok)] <;> rfl
  · simp (disch := decide) only [m60,m59,m58,m57,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero,nextPeer] <;> rfl

end Libp2p.ScoreDecay.RISCV64
