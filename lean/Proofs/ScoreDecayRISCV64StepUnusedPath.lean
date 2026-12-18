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


theorem stepUnused (e : Boundary c p s) (i : Nat) : Progress c p s (.unused i) := by
  intro ok t w initial
  obtain ⟨f,pc,sp,cur⟩ := initial
  obtain ⟨k9,k18,k19,k22⟩ := cur
  have l14 : Live c p s t 14 := f.live e pc
  let m14 := t
  obtain ⟨hi,h0⟩ := ok
  have nonzero := present e.valid.peers hi
  have test14 : m14.regs.get? .x19 = some (word (c.q.peerCount - i)) := by
    simp (disch := decide) only [m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  have br14 := branch14 e l14 test14
  dsimp only at br14
  erw [if_neg nonzero] at br14
  let m15 := proceed c.base 14 m14
  obtain ⟨h14,l15⟩ := l14.fall (j:=15) e rfl br14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  have ptr15 : m15.regs.get? .x18 = some (c.state+word (peer c.q i)) := by
    simp (disch := decide) only [m15,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  have ok15 : c.readable (c.state+word (peer c.q i)) 8 := ⟨rfl,.inr ⟨_,e.valid.control (.header i hi),rfl⟩⟩
  have read15 : loadWord p m15 (c.state+word (peer c.q i)) = c.q.peerHeader i := by
    rw [sameRead p (show m15.mem = t.mem from rfl)]
    exact f.snap.control (.header i hi)
  let m16 := advanceRegister c.base 15 m15 .x5 (c.q.peerHeader i)
  obtain ⟨h15,l16⟩ := l15.load (j:=16) (ptr:=c.state+word (peer c.q i)) (a:=c.state+word (peer c.q i)) (word:=c.q.peerHeader i) e
    (.Regidx 18) (.Regidx 5) 0 .x5 id rfl ok15 (alignRead e ok15) (BitVec.add_zero _)
    (reg18 _ _ ((prepare_read (by decide)).trans ptr15))
    read15 put5 rfl (by decide) rfl
  have r15 : Recorded c (event c.base 15 (some (c.state+word (peer c.q i),8))) m15 m16 := by
    apply h15.recorded
    change event c.base 15 ((m15.regs.get? .x18).map (fun y => (y + (0#64),8))) = _
    rw [ptr15]; simp
  have src16 : m16.regs.get? .x5 = some (c.q.peerHeader i) := by
    simp (disch := decide) only [m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  have ex16 := Slot.RISCV64.execute_srli (prepared c.base 16 m16) _ (.Regidx 5) (.Regidx 5) (c.q.peerHeader i)
    (reg5 _ _ ((prepare_read (by decide)).trans src16)) (put5 _ _)
  let m17 := advanceRegister c.base 16 m16 .x5 ((c.q.peerHeader i) >>> 32)
  obtain ⟨h16,l17⟩ := l16.writeReg (j:=17) e .x5 ((c.q.peerHeader i) >>> 32) rfl (by decide) rfl ex16
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  have test17 : m17.regs.get? .x5 = some (c.q.peerHeader i >>> 32) := by
    simp (disch := decide) only [m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  have br17 := branch17 e l17 test17
  dsimp only at br17
  erw [if_pos h0] at br17
  let m54 := redirect c.base 17 54 m17
  obtain ⟨h17,l54⟩ := l17.taken (j:=54) e br17
  have r17 : Recorded c (event c.base 17) m17 m54 := h17.recorded rfl
  have ptr54 : m54.regs.get? .x9 = some (c.state) := by
    simp (disch := decide) only [m54,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  have ok54 : c.readable (c.state+1352) 8 := ⟨rfl,.inr ⟨_,e.valid.control .topicCount,rfl⟩⟩
  have read54 : loadWord p m54 (c.state+1352) = word c.q.topicCount := by
    rw [sameRead p (show m54.mem = t.mem from rfl)]
    exact f.snap.control .topicCount
  let m55 := advanceRegister c.base 54 m54 .x5 (word c.q.topicCount)
  obtain ⟨h54,l55⟩ := l54.load (j:=55) (ptr:=c.state) (a:=c.state+1352) (word:=word c.q.topicCount) e
    (.Regidx 9) (.Regidx 5) 1352 .x5 id rfl ok54 (alignRead e ok54) rfl
    (reg9 _ _ ((prepare_read (by decide)).trans ptr54))
    read54 put5 rfl (by decide) rfl
  have r54 : Recorded c (event c.base 54 (some (c.state+1352,8))) m54 m55 := by
    apply h54.recorded
    change event c.base 54 ((m54.regs.get? .x9).map (fun y => (y + (1352#64),8))) = _
    rw [ptr54]; rfl
  have src55 : m55.regs.get? .x5 = some (word c.q.topicCount) := by
    simp (disch := decide) only [m55,m54,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  have ex55 := execute_slli (prepared c.base 55 m55) _ (.Regidx 5) (.Regidx 5) (word c.q.topicCount)
    (reg5 _ _ ((prepare_read (by decide)).trans src55)) (put5 _ _)
  let m56 := advanceRegister c.base 55 m55 .x5 ((word c.q.topicCount) <<< 6)
  obtain ⟨h55,l56⟩ := l55.writeReg (j:=56) e .x5 ((word c.q.topicCount) <<< 6) rfl (by decide) rfl ex55
  have r55 : Recorded c (event c.base 55) m55 m56 := h55.recorded rfl
  have lhs56 : m56.regs.get? .x22 = some (c.state+word (row c.q i 0)) := by
    simp (disch := decide) only [m56,m55,m54,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  have rhs56 : m56.regs.get? .x5 = some ((word c.q.topicCount <<< 6)) := by
    simp (disch := decide) only [m56,m55,m54,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  have ex56 := Observed.RISCV64.execute_add (prepared c.base 56 m56) _ (.Regidx 5) (.Regidx 22) (.Regidx 22) _ _
    (reg22 _ _ ((prepare_read (by decide)).trans lhs56)) (reg5 _ _ ((prepare_read (by decide)).trans rhs56)) (put22 _ _)
  let m57 := advanceRegister c.base 56 m56 .x22 (c.state+word (row c.q i 0) + (word c.q.topicCount <<< 6))
  obtain ⟨h56,l57⟩ := l56.writeReg (j:=57) e .x22 (c.state+word (row c.q i 0) + (word c.q.topicCount <<< 6)) rfl (by decide) rfl ex56
  have r56 : Recorded c (event c.base 56) m56 m57 := h56.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.q (.unused i)) m57 :=
    r14 (r15 (r16 (r17 (r54 (r55 (r56 (.done _)))))))
  refine ⟨m57,⟨m57,seg,rfl⟩,f.same l57.stable rfl,l57.pc,?_,?_ ,?_ ,?_ ,?_ ⟩
  · simp (disch := decide) only [m57,m56,m55,m54,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m57,m56,m55,m54,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m57,m56,m55,m54,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m57,m56,m55,m54,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m57,m56,m55,m54,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero,skipRow,← nextPeer] <;> rfl

end Libp2p.ScoreDecay.RISCV64
