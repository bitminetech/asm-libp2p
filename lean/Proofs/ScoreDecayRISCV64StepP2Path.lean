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


theorem stepP2 (e : Boundary c p s) (i j : Nat) : Progress c p s (.p2 i j) := by
  intro ok t w initial
  obtain ⟨f,pc,sp,cur⟩ := initial
  obtain ⟨k9,k18,k19,k22,k20,k21⟩ := cur
  have l29 : Live c p s t 29 := f.live e pc
  let m29 := t
  have src29 : m29.regs.get? .x22 = some (c.state+word (row c.q i j)) := by
    simp (disch := decide) only [m29,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  have ex29 := Observed.RISCV64.execute_addi (prepared c.base 29 m29) _ (.Regidx 22) (.Regidx 10) 24 _
    (reg22 _ _ ((prepare_read (by decide)).trans src29)) (put10 _ _)
  let m30 := advanceRegister c.base 29 m29 .x10 (c.state+word (row c.q i j)+24)
  obtain ⟨h29,l30⟩ := l29.writeReg (j:=30) e .x10 (c.state+word (row c.q i j)+24) rfl (by decide) rfl ex29
  have r29 : Recorded c (event c.base 29) m29 m30 := h29.recorded rfl
  have src30 : m30.regs.get? .x20 = some (c.state+word (topic c.q j)) := by
    simp (disch := decide) only [m30,m29,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  have ex30 := Observed.RISCV64.execute_addi (prepared c.base 30 m30) _ (.Regidx 20) (.Regidx 11) 360 _
    (reg20 _ _ ((prepare_read (by decide)).trans src30)) (put11 _ _)
  let m31 := advanceRegister c.base 30 m30 .x11 (c.state+word (topic c.q j)+360)
  obtain ⟨h30,l31⟩ := l30.writeReg (j:=31) e .x11 (c.state+word (topic c.q j)+360) rfl (by decide) rfl ex30
  have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
  have src31 : m31.regs.get? .x9 = some (c.state) := by
    simp (disch := decide) only [m31,m30,m29,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  have ex31 := Observed.RISCV64.execute_addi (prepared c.base 31 m31) _ (.Regidx 9) (.Regidx 12) 976 _
    (reg9 _ _ ((prepare_read (by decide)).trans src31)) (put12 _ _)
  let m32 := advanceRegister c.base 31 m31 .x12 (c.state+976)
  obtain ⟨h31,l32⟩ := l31.writeReg (j:=32) e .x12 (c.state+976) rfl (by decide) rfl ex31
  have r31 : Recorded c (event c.base 31) m31 m32 := h31.recorded rfl
  let m33 := enterD32 c.base m32
  obtain ⟨h32,st⟩ := transferD32 e l32
  have r32 : Recorded c (event c.base 32) m32 m33 := h32.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.q (.p2 i j)) m33 :=
    r29 (r30 (r31 (r32 (.done _))))
  have args : Args c m33 (.p2 i j) (⟨row c.q i j + 24,topic c.q j + 360⟩) := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · change (enterD32 c.base m32).regs.get? .x1 = some (c.base+132)
      rw [enterD32,read_put_other _ _ _ _ (by decide),read_put,linkD32]
    · simp (disch := decide) only [m33,m32,m31,m30,m29,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
    · simp (disch := decide) only [m33,m32,m31,m30,m29,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero,behaviour,word,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
    · simp (disch := decide) only [m33,m32,m31,m30,m29,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero,behaviour,word,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
    · simp (disch := decide) only [m33,m32,m31,m30,m29,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero,behaviour,word,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  obtain ⟨u,call,post,returned,kept⟩ := invoke e (f.same st (u:=m33) rfl)
    (k:=.p2 i j) (a:=⟨row c.q i j + 24,topic c.q j + 360⟩) ok rfl args
  refine ⟨u,⟨m33,seg,call⟩,post,returned,?_,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · exact (kept .x2 rfl).trans (by simp (disch := decide) only [m33,m32,m31,m30,m29,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)
  · exact (kept .x9 rfl).trans (by simp (disch := decide) only [m33,m32,m31,m30,m29,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)
  · exact (kept .x18 rfl).trans (by simp (disch := decide) only [m33,m32,m31,m30,m29,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)
  · exact (kept .x19 rfl).trans (by simp (disch := decide) only [m33,m32,m31,m30,m29,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)
  · exact (kept .x22 rfl).trans (by simp (disch := decide) only [m33,m32,m31,m30,m29,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)
  · exact (kept .x20 rfl).trans (by simp (disch := decide) only [m33,m32,m31,m30,m29,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)
  · exact (kept .x21 rfl).trans (by simp (disch := decide) only [m33,m32,m31,m30,m29,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)

end Libp2p.ScoreDecay.RISCV64
