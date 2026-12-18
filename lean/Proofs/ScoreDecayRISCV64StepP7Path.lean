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


theorem stepP7 (e : Boundary c p s) (i : Nat) : Progress c p s (.p7 i) := by
  intro ok t w initial
  obtain ⟨f,pc,sp,cur⟩ := initial
  obtain ⟨k9,k18,k19,k22,k20,k21⟩ := cur
  have l21 : Live c p s t 21 := f.live e pc
  let m21 := t
  have test21 : m21.regs.get? .x21 = some (word (c.q.topicCount - c.q.topicCount)) := by
    simp (disch := decide) only [m21,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  have br21 := branch21 e l21 test21
  dsimp only at br21
  erw [if_pos (show word (c.q.topicCount - c.q.topicCount) = 0#64 by simp [word])] at br21
  let m49 := redirect c.base 21 49 m21
  obtain ⟨h21,l49⟩ := l21.taken (j:=49) e br21
  have r21 : Recorded c (event c.base 21) m21 m49 := h21.recorded rfl
  have src49 : m49.regs.get? .x18 = some (c.state+word (peer c.q i)) := by
    simp (disch := decide) only [m49,m21,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  have ex49 := Observed.RISCV64.execute_addi (prepared c.base 49 m49) _ (.Regidx 18) (.Regidx 10) 128 _
    (reg18 _ _ ((prepare_read (by decide)).trans src49)) (put10 _ _)
  let m50 := advanceRegister c.base 49 m49 .x10 (c.state+word (peer c.q i)+128)
  obtain ⟨h49,l50⟩ := l49.writeReg (j:=50) e .x10 (c.state+word (peer c.q i)+128) rfl (by decide) rfl ex49
  have r49 : Recorded c (event c.base 49) m49 m50 := h49.recorded rfl
  have src50 : m50.regs.get? .x9 = some (c.state) := by
    simp (disch := decide) only [m50,m49,m21,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  have ex50 := Observed.RISCV64.execute_addi (prepared c.base 50 m50) _ (.Regidx 9) (.Regidx 11) 1032 _
    (reg9 _ _ ((prepare_read (by decide)).trans src50)) (put11 _ _)
  let m51 := advanceRegister c.base 50 m50 .x11 (c.state+1032)
  obtain ⟨h50,l51⟩ := l50.writeReg (j:=51) e .x11 (c.state+1032) rfl (by decide) rfl ex50
  have r50 : Recorded c (event c.base 50) m50 m51 := h50.recorded rfl
  have src51 : m51.regs.get? .x9 = some (c.state) := by
    simp (disch := decide) only [m51,m50,m49,m21,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  have ex51 := Observed.RISCV64.execute_addi (prepared c.base 51 m51) _ (.Regidx 9) (.Regidx 12) 976 _
    (reg9 _ _ ((prepare_read (by decide)).trans src51)) (put12 _ _)
  let m52 := advanceRegister c.base 51 m51 .x12 (c.state+976)
  obtain ⟨h51,l52⟩ := l51.writeReg (j:=52) e .x12 (c.state+976) rfl (by decide) rfl ex51
  have r51 : Recorded c (event c.base 51) m51 m52 := h51.recorded rfl
  let m53 := enterD52 c.base m52
  obtain ⟨h52,st⟩ := transferD52 e l52
  have r52 : Recorded c (event c.base 52) m52 m53 := h52.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.q (.p7 i)) m53 :=
    r21 (r49 (r50 (r51 (r52 (.done _)))))
  have args : Args c m53 (.p7 i) (behaviour c.q i) := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · change (enterD52 c.base m52).regs.get? .x1 = some (c.base+212)
      rw [enterD52,read_put_other _ _ _ _ (by decide),read_put,linkD52]
    · simp (disch := decide) only [m53,m52,m51,m50,m49,m21,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
    · simp (disch := decide) only [m53,m52,m51,m50,m49,m21,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero,behaviour,word,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
    · simp (disch := decide) only [m53,m52,m51,m50,m49,m21,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero,behaviour,word,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
    · simp (disch := decide) only [m53,m52,m51,m50,m49,m21,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero,behaviour,word,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  obtain ⟨u,call,post,returned,kept⟩ := invoke e (f.same st (u:=m53) rfl)
    (k:=.p7 i) (a:=behaviour c.q i) ok rfl args
  refine ⟨u,⟨m53,seg,call⟩,post,returned,?_,?_ ,?_ ,?_ ,?_ ⟩
  · exact (kept .x2 rfl).trans (by simp (disch := decide) only [m53,m52,m51,m50,m49,m21,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)
  · exact (kept .x9 rfl).trans (by simp (disch := decide) only [m53,m52,m51,m50,m49,m21,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)
  · exact (kept .x18 rfl).trans (by simp (disch := decide) only [m53,m52,m51,m50,m49,m21,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)
  · exact (kept .x19 rfl).trans (by simp (disch := decide) only [m53,m52,m51,m50,m49,m21,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)
  · exact (kept .x22 rfl).trans (by simp (disch := decide) only [m53,m52,m51,m50,m49,m21,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl)

end Libp2p.ScoreDecay.RISCV64
