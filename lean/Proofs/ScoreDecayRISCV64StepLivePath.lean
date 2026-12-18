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


theorem stepLive (e : Boundary c p s) (i : Nat) : Progress c p s (.live i) := by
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
  erw [if_neg h0] at br17
  let m18 := proceed c.base 17 m17
  obtain ⟨h17,l18⟩ := l17.fall (j:=18) e rfl br17
  have r17 : Recorded c (event c.base 17) m17 m18 := h17.recorded rfl
  have ptr18 : m18.regs.get? .x9 = some (c.state) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  have ok18 : c.readable (c.state+1344) 8 := ⟨rfl,.inr ⟨_,e.valid.control .topics,rfl⟩⟩
  have read18 : loadWord p m18 (c.state+1344) = word c.q.topics := by
    rw [sameRead p (show m18.mem = t.mem from rfl)]
    exact f.snap.control .topics
  let m19 := advanceRegister c.base 18 m18 .x20 (word c.q.topics)
  obtain ⟨h18,l19⟩ := l18.load (j:=19) (ptr:=c.state) (a:=c.state+1344) (word:=word c.q.topics) e
    (.Regidx 9) (.Regidx 20) 1344 .x20 id rfl ok18 (alignRead e ok18) rfl
    (reg9 _ _ ((prepare_read (by decide)).trans ptr18))
    read18 put20 rfl (by decide) rfl
  have r18 : Recorded c (event c.base 18 (some (c.state+1344,8))) m18 m19 := by
    apply h18.recorded
    change event c.base 18 ((m18.regs.get? .x9).map (fun y => (y + (1344#64),8))) = _
    rw [ptr18]; rfl
  have lhs19 : m19.regs.get? .x9 = some (c.state) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  have rhs19 : m19.regs.get? .x20 = some (word c.q.topics) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  have ex19 := Observed.RISCV64.execute_add (prepared c.base 19 m19) _ (.Regidx 20) (.Regidx 9) (.Regidx 20) _ _
    (reg9 _ _ ((prepare_read (by decide)).trans lhs19)) (reg20 _ _ ((prepare_read (by decide)).trans rhs19)) (put20 _ _)
  let m20 := advanceRegister c.base 19 m19 .x20 (c.state + word c.q.topics)
  obtain ⟨h19,l20⟩ := l19.writeReg (j:=20) e .x20 (c.state + word c.q.topics) rfl (by decide) rfl ex19
  have r19 : Recorded c (event c.base 19) m19 m20 := h19.recorded rfl
  have ptr20 : m20.regs.get? .x9 = some (c.state) := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  have ok20 : c.readable (c.state+1352) 8 := ⟨rfl,.inr ⟨_,e.valid.control .topicCount,rfl⟩⟩
  have read20 : loadWord p m20 (c.state+1352) = word c.q.topicCount := by
    rw [sameRead p (show m20.mem = t.mem from rfl)]
    exact f.snap.control .topicCount
  let m21 := advanceRegister c.base 20 m20 .x21 (word c.q.topicCount)
  obtain ⟨h20,l21⟩ := l20.load (j:=21) (ptr:=c.state) (a:=c.state+1352) (word:=word c.q.topicCount) e
    (.Regidx 9) (.Regidx 21) 1352 .x21 id rfl ok20 (alignRead e ok20) rfl
    (reg9 _ _ ((prepare_read (by decide)).trans ptr20))
    read20 put21 rfl (by decide) rfl
  have r20 : Recorded c (event c.base 20 (some (c.state+1352,8))) m20 m21 := by
    apply h20.recorded
    change event c.base 20 ((m20.regs.get? .x9).map (fun y => (y + (1352#64),8))) = _
    rw [ptr20]; rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.q (.live i)) m21 :=
    r14 (r15 (r16 (r17 (r18 (r19 (r20 (.done _)))))))
  refine ⟨m21,⟨m21,seg,rfl⟩,f.same l21.stable rfl,l21.pc,?_,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero,topic,Nat.zero_mul,Nat.add_zero] <;> rfl
  · simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k9,k18,k19,k22,BitVec.add_zero,Nat.sub_zero] <;> rfl

end Libp2p.ScoreDecay.RISCV64
