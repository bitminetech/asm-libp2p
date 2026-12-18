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


theorem stepP3 (e : Boundary c p s) (i j : Nat) : Progress c p s (.p3 i j) := by
  intro ok t w initial
  obtain ⟨f,pc,sp,cur⟩ := initial
  obtain ⟨k9,k18,k19,k22,k20,k21⟩ := cur
  have l33 : Live c p s t 33 := f.live e pc
  let m33 := t
  have src33 : m33.regs.get? .x22 = some (c.state+word (row c.q i j)) := by
    simp (disch := decide) only [m33,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  have ex33 := Observed.RISCV64.execute_addi (prepared c.base 33 m33) _ (.Regidx 22) (.Regidx 10) 32 _
    (reg22 _ _ ((prepare_read (by decide)).trans src33)) (put10 _ _)
  let m34 := advanceRegister c.base 33 m33 .x10 (c.state+word (row c.q i j)+32)
  obtain ⟨h33,l34⟩ := l33.writeReg (j:=34) e .x10 (c.state+word (row c.q i j)+32) rfl (by decide) rfl ex33
  have r33 : Recorded c (event c.base 33) m33 m34 := h33.recorded rfl
  have src34 : m34.regs.get? .x20 = some (c.state+word (topic c.q j)) := by
    simp (disch := decide) only [m34,m33,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  have ex34 := Observed.RISCV64.execute_addi (prepared c.base 34 m34) _ (.Regidx 20) (.Regidx 11) 384 _
    (reg20 _ _ ((prepare_read (by decide)).trans src34)) (put11 _ _)
  let m35 := advanceRegister c.base 34 m34 .x11 (c.state+word (topic c.q j)+384)
  obtain ⟨h34,l35⟩ := l34.writeReg (j:=35) e .x11 (c.state+word (topic c.q j)+384) rfl (by decide) rfl ex34
  have r34 : Recorded c (event c.base 34) m34 m35 := h34.recorded rfl
  have src35 : m35.regs.get? .x9 = some (c.state) := by
    simp (disch := decide) only [m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  have ex35 := Observed.RISCV64.execute_addi (prepared c.base 35 m35) _ (.Regidx 9) (.Regidx 12) 976 _
    (reg9 _ _ ((prepare_read (by decide)).trans src35)) (put12 _ _)
  let m36 := advanceRegister c.base 35 m35 .x12 (c.state+976)
  obtain ⟨h35,l36⟩ := l35.writeReg (j:=36) e .x12 (c.state+976) rfl (by decide) rfl ex35
  have r35 : Recorded c (event c.base 35) m35 m36 := h35.recorded rfl
  let m37 := enterD36 c.base m36
  obtain ⟨h36,st⟩ := transferD36 e l36
  have r36 : Recorded c (event c.base 36) m36 m37 := h36.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.q (.p3 i j)) m37 :=
    r33 (r34 (r35 (r36 (.done _))))
  have args : Args c m37 (.p3 i j) (⟨row c.q i j + 32,topic c.q j + 384⟩) := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · change (enterD36 c.base m36).regs.get? .x1 = some (c.base+148)
      rw [enterD36,read_put_other _ _ _ _ (by decide),read_put,linkD36]
    · simp (disch := decide) only [m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
    · simp (disch := decide) only [m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero,behaviour,word,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
    · simp (disch := decide) only [m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero,behaviour,word,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
    · simp (disch := decide) only [m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero,behaviour,word,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  obtain ⟨u,call,post,returned,kept⟩ := invoke e (f.same st (u:=m37) rfl)
    (k:=.p3 i j) (a:=⟨row c.q i j + 32,topic c.q j + 384⟩) ok rfl args
  refine ⟨u,⟨m37,seg,call⟩,post,returned,?_,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · exact (kept .x2 rfl).trans (by simp (disch := decide) only [m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)
  · exact (kept .x9 rfl).trans (by simp (disch := decide) only [m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)
  · exact (kept .x18 rfl).trans (by simp (disch := decide) only [m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)
  · exact (kept .x19 rfl).trans (by simp (disch := decide) only [m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)
  · exact (kept .x22 rfl).trans (by simp (disch := decide) only [m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)
  · exact (kept .x20 rfl).trans (by simp (disch := decide) only [m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)
  · exact (kept .x21 rfl).trans (by simp (disch := decide) only [m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)

end Libp2p.ScoreDecay.RISCV64
