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


theorem stepDisabled (e : Boundary c p s) (i j : Nat) : Progress c p s (.disabled i j) := by
  intro ok t w initial
  obtain ⟨f,pc,sp,cur⟩ := initial
  obtain ⟨k9,k18,k19,k22,k20,k21⟩ := cur
  have l21 : Live c p s t 21 := f.live e pc
  let m21 := t
  obtain ⟨hi,hj,h0,h1,h2⟩ := ok
  have nonzero := present e.valid.topics hj
  have test21 : m21.regs.get? .x21 = some (word (c.q.topicCount - j)) := by
    simp (disch := decide) only [m21,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  have br21 := branch21 e l21 test21
  dsimp only at br21
  erw [if_neg nonzero] at br21
  let m22 := proceed c.base 21 m21
  obtain ⟨h21,l22⟩ := l21.fall (j:=22) e rfl br21
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  have ptr22 : m22.regs.get? .x20 = some (c.state+word (topic c.q j)) := by
    simp (disch := decide) only [m22,m21,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  have ok22 : c.readable (c.state+word (topic c.q j)) 8 := ⟨rfl,.inr ⟨_,e.valid.control (.used j hj),rfl⟩⟩
  have read22 : loadWord p m22 (c.state+word (topic c.q j)) = c.q.used j := by
    rw [sameRead p (show m22.mem = t.mem from rfl)]
    exact f.snap.control (.used j hj)
  let m23 := advanceRegister c.base 22 m22 .x5 (c.q.used j)
  obtain ⟨h22,l23⟩ := l22.load (j:=23) (ptr:=c.state+word (topic c.q j)) (a:=c.state+word (topic c.q j)) (word:=c.q.used j) e
    (.Regidx 20) (.Regidx 5) 0 .x5 id rfl ok22 (alignRead e ok22) (BitVec.add_zero _)
    (reg20 _ _ ((prepare_read (by decide)).trans ptr22))
    read22 put5 rfl (by decide) rfl
  have r22 : Recorded c (event c.base 22 (some (c.state+word (topic c.q j),8))) m22 m23 := by
    apply h22.recorded
    change event c.base 22 ((m22.regs.get? .x20).map (fun y => (y + (0#64),8))) = _
    rw [ptr22]; simp
  have test23 : m23.regs.get? .x5 = some (c.q.used j) := by
    simp (disch := decide) only [m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  have br23 := branch23 e l23 test23
  dsimp only at br23
  erw [if_neg h0] at br23
  let m24 := proceed c.base 23 m23
  obtain ⟨h23,l24⟩ := l23.fall (j:=24) e rfl br23
  have r23 : Recorded c (event c.base 23) m23 m24 := h23.recorded rfl
  have ptr24 : m24.regs.get? .x20 = some (c.state+word (topic c.q j)) := by
    simp (disch := decide) only [m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  have ok24 : c.readable (c.state+word (topic c.q j)+8) 8 := ⟨rfl,.inr ⟨_,e.valid.control (.flags j hj),by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩⟩
  have read24 : loadWord p m24 (c.state+word (topic c.q j)+8) = c.q.flags j := by
    rw [sameRead p (show m24.mem = t.mem from rfl)]
    simpa [view,word,BitVec.ofNat_add,BitVec.add_assoc] using f.snap.control (.flags j hj)
  let m25 := advanceRegister c.base 24 m24 .x5 (c.q.flags j)
  obtain ⟨h24,l25⟩ := l24.load (j:=25) (ptr:=c.state+word (topic c.q j)) (a:=c.state+word (topic c.q j)+8) (word:=c.q.flags j) e
    (.Regidx 20) (.Regidx 5) 8 .x5 id rfl ok24 (alignRead e ok24) rfl
    (reg20 _ _ ((prepare_read (by decide)).trans ptr24))
    read24 put5 rfl (by decide) rfl
  have r24 : Recorded c (event c.base 24 (some (c.state+word (topic c.q j)+8,8))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x20).map (fun y => (y + (8#64),8))) = _
    rw [ptr24]; rfl
  have src25 : m25.regs.get? .x5 = some (c.q.flags j) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  have ex25 := ShellSize.RISCV64.execute_andi (prepared c.base 25 m25) _ (.Regidx 5) (.Regidx 5) 2 _
    (reg5 _ _ ((prepare_read (by decide)).trans src25)) (put5 _ _)
  let m26 := advanceRegister c.base 25 m25 .x5 (c.q.flags j &&& 2)
  obtain ⟨h25,l26⟩ := l25.writeReg (j:=26) e .x5 (c.q.flags j &&& 2) rfl (by decide) rfl ex25
  have r25 : Recorded c (event c.base 25) m25 m26 := h25.recorded rfl
  have test26 : m26.regs.get? .x5 = some (c.q.flags j &&& 2) := by
    simp (disch := decide) only [m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  have br26 := branch26 e l26 test26
  dsimp only at br26
  erw [if_neg h1] at br26
  let m27 := proceed c.base 26 m26
  obtain ⟨h26,l27⟩ := l26.fall (j:=27) e rfl br26
  have r26 : Recorded c (event c.base 26) m26 m27 := h26.recorded rfl
  have ptr27 : m27.regs.get? .x9 = some (c.state) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  have ok27 : c.readable (c.state+920) 8 := ⟨rfl,.inr ⟨_,e.valid.control .scoring,rfl⟩⟩
  have read27 : loadWord p m27 (c.state+920) = c.q.scoring := by
    rw [sameRead p (show m27.mem = t.mem from rfl)]
    exact f.snap.control .scoring
  let m28 := advanceRegister c.base 27 m27 .x5 (c.q.scoring)
  obtain ⟨h27,l28⟩ := l27.load (j:=28) (ptr:=c.state) (a:=c.state+920) (word:=c.q.scoring) e
    (.Regidx 9) (.Regidx 5) 920 .x5 id rfl ok27 (alignRead e ok27) rfl
    (reg9 _ _ ((prepare_read (by decide)).trans ptr27))
    read27 put5 rfl (by decide) rfl
  have r27 : Recorded c (event c.base 27 (some (c.state+920,8))) m27 m28 := by
    apply h27.recorded
    change event c.base 27 ((m27.regs.get? .x9).map (fun y => (y + (920#64),8))) = _
    rw [ptr27]; rfl
  have test28 : m28.regs.get? .x5 = some (c.q.scoring) := by
    simp (disch := decide) only [m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  have br28 := branch28 e l28 test28
  dsimp only at br28
  erw [if_pos h2] at br28
  let m45 := redirect c.base 28 45 m28
  obtain ⟨h28,l45⟩ := l28.taken (j:=45) e br28
  have r28 : Recorded c (event c.base 28) m28 m45 := h28.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.q (.disabled i j)) m45 :=
    r21 (r22 (r23 (r24 (r25 (r26 (r27 (r28 (.done _))))))))
  refine ⟨m45,⟨m45,seg,rfl⟩,f.same l45.stable rfl,l45.pc,?_,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · simp (disch := decide) only [m45,m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m45,m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m45,m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m45,m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m45,m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m45,m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m45,m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,k20,k21,BitVec.add_zero] <;> rfl

end Libp2p.ScoreDecay.RISCV64
