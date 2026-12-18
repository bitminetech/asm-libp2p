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


theorem stepP4 (e : Boundary c p s) (i j : Nat) : Progress c p s (.p4 i j) := by
  intro ok t w initial
  obtain ⟨f,pc,sp,cur⟩ := initial
  obtain ⟨k9,k18,k19,k22,k20,k21⟩ := cur
  have l41 : Live c p s t 41 := f.live e pc
  let m41 := t
  have src41 : m41.regs.get? .x22 = some (c.state+word (row c.q i j)) := by
    simp (disch := decide) only [m41,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  have ex41 := Observed.RISCV64.execute_addi (prepared c.base 41 m41) _ (.Regidx 22) (.Regidx 10) 48 _
    (reg22 _ _ ((prepare_read (by decide)).trans src41)) (put10 _ _)
  let m42 := advanceRegister c.base 41 m41 .x10 (c.state+word (row c.q i j)+48)
  obtain ⟨h41,l42⟩ := l41.writeReg (j:=42) e .x10 (c.state+word (row c.q i j)+48) rfl (by decide) rfl ex41
  have r41 : Recorded c (event c.base 41) m41 m42 := h41.recorded rfl
  have src42 : m42.regs.get? .x20 = some (c.state+word (topic c.q j)) := by
    simp (disch := decide) only [m42,m41,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  have ex42 := Observed.RISCV64.execute_addi (prepared c.base 42 m42) _ (.Regidx 20) (.Regidx 11) 448 _
    (reg20 _ _ ((prepare_read (by decide)).trans src42)) (put11 _ _)
  let m43 := advanceRegister c.base 42 m42 .x11 (c.state+word (topic c.q j)+448)
  obtain ⟨h42,l43⟩ := l42.writeReg (j:=43) e .x11 (c.state+word (topic c.q j)+448) rfl (by decide) rfl ex42
  have r42 : Recorded c (event c.base 42) m42 m43 := h42.recorded rfl
  have src43 : m43.regs.get? .x9 = some (c.state) := by
    simp (disch := decide) only [m43,m42,m41,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  have ex43 := Observed.RISCV64.execute_addi (prepared c.base 43 m43) _ (.Regidx 9) (.Regidx 12) 976 _
    (reg9 _ _ ((prepare_read (by decide)).trans src43)) (put12 _ _)
  let m44 := advanceRegister c.base 43 m43 .x12 (c.state+976)
  obtain ⟨h43,l44⟩ := l43.writeReg (j:=44) e .x12 (c.state+976) rfl (by decide) rfl ex43
  have r43 : Recorded c (event c.base 43) m43 m44 := h43.recorded rfl
  let m45 := enterD44 c.base m44
  obtain ⟨h44,st⟩ := transferD44 e l44
  have r44 : Recorded c (event c.base 44) m44 m45 := h44.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.q (.p4 i j)) m45 :=
    r41 (r42 (r43 (r44 (.done _))))
  have args : Args c m45 (.p4 i j) (⟨row c.q i j + 48,topic c.q j + 448⟩) := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · change (enterD44 c.base m44).regs.get? .x1 = some (c.base+180)
      rw [enterD44,read_put_other _ _ _ _ (by decide),read_put,linkD44]
    · simp (disch := decide) only [m45,m44,m43,m42,m41,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
    · simp (disch := decide) only [m45,m44,m43,m42,m41,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero,behaviour,word,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
    · simp (disch := decide) only [m45,m44,m43,m42,m41,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero,behaviour,word,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
    · simp (disch := decide) only [m45,m44,m43,m42,m41,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero,behaviour,word,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  obtain ⟨u,call,post,returned,kept⟩ := invoke e (f.same st (u:=m45) rfl)
    (k:=.p4 i j) (a:=⟨row c.q i j + 48,topic c.q j + 448⟩) ok rfl args
  refine ⟨u,⟨m45,seg,call⟩,post,returned,?_,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · exact (kept .x2 rfl).trans (by simp (disch := decide) only [m45,m44,m43,m42,m41,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)
  · exact (kept .x9 rfl).trans (by simp (disch := decide) only [m45,m44,m43,m42,m41,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)
  · exact (kept .x18 rfl).trans (by simp (disch := decide) only [m45,m44,m43,m42,m41,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)
  · exact (kept .x19 rfl).trans (by simp (disch := decide) only [m45,m44,m43,m42,m41,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)
  · exact (kept .x22 rfl).trans (by simp (disch := decide) only [m45,m44,m43,m42,m41,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)
  · exact (kept .x20 rfl).trans (by simp (disch := decide) only [m45,m44,m43,m42,m41,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)
  · exact (kept .x21 rfl).trans (by simp (disch := decide) only [m45,m44,m43,m42,m41,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)

end Libp2p.ScoreDecay.RISCV64
