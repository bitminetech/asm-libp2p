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


theorem stepP3b (e : Boundary c p s) (i j : Nat) : Progress c p s (.p3b i j) := by
  intro ok t w initial
  obtain ⟨f,pc,sp,cur⟩ := initial
  obtain ⟨k9,k18,k19,k22,k20,k21⟩ := cur
  have l37 : Live c p s t 37 := f.live e pc
  let m37 := t
  have src37 : m37.regs.get? .x22 = some (c.state+word (row c.q i j)) := by
    simp (disch := decide) only [m37,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  have ex37 := Observed.RISCV64.execute_addi (prepared c.base 37 m37) _ (.Regidx 22) (.Regidx 10) 40 _
    (reg22 _ _ ((prepare_read (by decide)).trans src37)) (put10 _ _)
  let m38 := advanceRegister c.base 37 m37 .x10 (c.state+word (row c.q i j)+40)
  obtain ⟨h37,l38⟩ := l37.writeReg (j:=38) e .x10 (c.state+word (row c.q i j)+40) rfl (by decide) rfl ex37
  have r37 : Recorded c (event c.base 37) m37 m38 := h37.recorded rfl
  have src38 : m38.regs.get? .x20 = some (c.state+word (topic c.q j)) := by
    simp (disch := decide) only [m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  have ex38 := Observed.RISCV64.execute_addi (prepared c.base 38 m38) _ (.Regidx 20) (.Regidx 11) 432 _
    (reg20 _ _ ((prepare_read (by decide)).trans src38)) (put11 _ _)
  let m39 := advanceRegister c.base 38 m38 .x11 (c.state+word (topic c.q j)+432)
  obtain ⟨h38,l39⟩ := l38.writeReg (j:=39) e .x11 (c.state+word (topic c.q j)+432) rfl (by decide) rfl ex38
  have r38 : Recorded c (event c.base 38) m38 m39 := h38.recorded rfl
  have src39 : m39.regs.get? .x9 = some (c.state) := by
    simp (disch := decide) only [m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  have ex39 := Observed.RISCV64.execute_addi (prepared c.base 39 m39) _ (.Regidx 9) (.Regidx 12) 976 _
    (reg9 _ _ ((prepare_read (by decide)).trans src39)) (put12 _ _)
  let m40 := advanceRegister c.base 39 m39 .x12 (c.state+976)
  obtain ⟨h39,l40⟩ := l39.writeReg (j:=40) e .x12 (c.state+976) rfl (by decide) rfl ex39
  have r39 : Recorded c (event c.base 39) m39 m40 := h39.recorded rfl
  let m41 := enterD40 c.base m40
  obtain ⟨h40,st⟩ := transferD40 e l40
  have r40 : Recorded c (event c.base 40) m40 m41 := h40.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.q (.p3b i j)) m41 :=
    r37 (r38 (r39 (r40 (.done _))))
  have args : Args c m41 (.p3b i j) (⟨row c.q i j + 40,topic c.q j + 432⟩) := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · change (enterD40 c.base m40).regs.get? .x1 = some (c.base+164)
      rw [enterD40,read_put_other _ _ _ _ (by decide),read_put,linkD40]
    · simp (disch := decide) only [m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
    · simp (disch := decide) only [m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero,behaviour,word,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
    · simp (disch := decide) only [m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero,behaviour,word,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
    · simp (disch := decide) only [m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero,behaviour,word,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  obtain ⟨u,call,post,returned,kept⟩ := invoke e (f.same st (u:=m41) rfl)
    (k:=.p3b i j) (a:=⟨row c.q i j + 40,topic c.q j + 432⟩) ok rfl args
  refine ⟨u,⟨m41,seg,call⟩,post,returned,?_,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · exact (kept .x2 rfl).trans (by simp (disch := decide) only [m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)
  · exact (kept .x9 rfl).trans (by simp (disch := decide) only [m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)
  · exact (kept .x18 rfl).trans (by simp (disch := decide) only [m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)
  · exact (kept .x19 rfl).trans (by simp (disch := decide) only [m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)
  · exact (kept .x22 rfl).trans (by simp (disch := decide) only [m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)
  · exact (kept .x20 rfl).trans (by simp (disch := decide) only [m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)
  · exact (kept .x21 rfl).trans (by simp (disch := decide) only [m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)

end Libp2p.ScoreDecay.RISCV64
