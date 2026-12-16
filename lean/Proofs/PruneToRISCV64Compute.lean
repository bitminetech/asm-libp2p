import Proofs.HeapFreeRISCV64Scalar
import Proofs.PruneToRISCV64Start
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps
import Proofs.BehaviourPenaltyRISCV64Retire
noncomputable section
namespace Libp2p.PruneTo.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


structure Ready (c : Call) (p : Mapping) (s t : Machine) : Prop where
  live : Live c p s t 30
  mem : t.mem = (spills c p s).mem
  x2 : t.regs.get? .x2 = some (c.frame)
  x12 : t.regs.get? .x12 = some (deadline c.q)
  x15 : t.regs.get? .x15 = some (cell c.state c.q)
  x16 : t.regs.get? .x16 = some (peerOffset c.q)
  x17 : t.regs.get? .x17 = some (topicOffset c.q)
  x5 : t.regs.get? .x5 = some (c.q.duration)

private theorem selectDeadline (q : Request) :
    ((q.previous ^^^ (q.now+q.duration)) &&&
      (0 - ShellRoom.RISCV64.borrow (q.now+q.duration) q.previous)) ^^^
        (q.now+q.duration) = deadline q := by
  unfold deadline ShellRoom.RISCV64.borrow
  split
  · rw [show (0:Word)-1 = BitVec.allOnes 64 by decide,BitVec.and_allOnes,BitVec.xor_assoc,
      BitVec.xor_self,BitVec.xor_zero]
  · simp

theorem compute (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (initial c ++ calculate c) u ∧ Ready c p s u := by
  obtain ⟨m3,r,l3,sp,st,ar,mem⟩ := start e
  have ptr3 : m3.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,sp,st,ar]
  have ok3 : c.readable (c.input) 8 := ⟨rfl,.inr (.inl rfl)⟩
  have read3 : loadWord p m3 (c.input) = word c.q.peer := by
    have same : m3.mem = (spills c p s).mem := mem
    rw [sameRead p same]
    exact (readField e (.inl rfl)).trans e.inputs.peer
  let m4 := advanceRegister c.base 3 m3 .x12 (word c.q.peer)
  obtain ⟨h3,l4⟩ := l3.load (j:=4) (ptr:=c.input) (a:=c.input) (word:=word c.q.peer) e
    (.Regidx 11) (.Regidx 12) 0 .x12 id rfl ok3 (e.aligned _ (.inl ok3)) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans ptr3)) read3 put12 rfl (by decide) rfl
  have r3 : Recorded c (event c.base 3 (some (c.input,8))) m3 m4 := by
    apply h3.recorded
    change event c.base 3 ((m3.regs.get? .x11).map (fun y => (y + (0#64),8))) = _
    rw [ptr3]; simp
  have ptr4 : m4.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m4,advance_other,advance_known,store_other,sp,st,ar]
  have ok4 : c.readable (c.input+8) 8 := ⟨rfl,.inr (.inr (.inl rfl))⟩
  have read4 : loadWord p m4 (c.input+8) = word c.q.topic := by
    have same : m4.mem = (spills c p s).mem := mem
    rw [sameRead p same]
    exact (readField e (.inr (.inl rfl))).trans e.inputs.topic
  let m5 := advanceRegister c.base 4 m4 .x13 (word c.q.topic)
  obtain ⟨h4,l5⟩ := l4.load (j:=5) (ptr:=c.input) (a:=c.input+8) (word:=word c.q.topic) e
    (.Regidx 11) (.Regidx 13) 8 .x13 id rfl ok4 (e.aligned _ (.inl ok4)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr4)) read4 put13 rfl (by decide) rfl
  have r4 : Recorded c (event c.base 4 (some (c.input+8,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x11).map (fun y => (y + (8#64),8))) = _
    rw [ptr4]; rfl
  have ptr5 : m5.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have ok5 : c.readable (c.input+16) 8 := ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩
  have read5 : loadWord p m5 (c.input+16) = c.q.now := by
    have same : m5.mem = (spills c p s).mem := mem
    rw [sameRead p same]
    exact (readField e (.inr (.inr (.inl rfl)))).trans e.inputs.now
  let m6 := advanceRegister c.base 5 m5 .x14 (c.q.now)
  obtain ⟨h5,l6⟩ := l5.load (j:=6) (ptr:=c.input) (a:=c.input+16) (word:=c.q.now) e
    (.Regidx 11) (.Regidx 14) 16 .x14 id rfl ok5 (e.aligned _ (.inl ok5)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr5)) read5 put14 rfl (by decide) rfl
  have r5 : Recorded c (event c.base 5 (some (c.input+16,8))) m5 m6 := by
    apply h5.recorded
    change event c.base 5 ((m5.regs.get? .x11).map (fun y => (y + (16#64),8))) = _
    rw [ptr5]; rfl
  have ptr6 : m6.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have ok6 : c.readable (c.state+1352) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inl rfl))))⟩
  have read6 : loadWord p m6 (c.state+1352) = word c.q.topics := by
    have same : m6.mem = (spills c p s).mem := mem
    rw [sameRead p same]
    exact (readField e (.inr (.inr (.inr (.inl rfl))))).trans e.inputs.count
  let m7 := advanceRegister c.base 6 m6 .x15 (word c.q.topics)
  obtain ⟨h6,l7⟩ := l6.load (j:=7) (ptr:=c.state) (a:=c.state+1352) (word:=word c.q.topics) e
    (.Regidx 10) (.Regidx 15) 1352 .x15 id rfl ok6 (e.aligned _ (.inl ok6)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr6)) read6 put15 rfl (by decide) rfl
  have r6 : Recorded c (event c.base 6 (some (c.state+1352,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x10).map (fun y => (y + (1352#64),8))) = _
    rw [ptr6]; rfl
  have lhs7 : m7.regs.get? .x12 = some (word c.q.peer) := by
    simp (disch := decide) only [m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have rhs7 : m7.regs.get? .x15 = some (word c.q.topics) := by
    simp (disch := decide) only [m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have ex7 := ShellSize.RISCV64.execute_multiply (prepared c.base 7 m7) (.Regidx 12) (.Regidx 15) (.Regidx 15) _ _ _
    (reg12 _ _ ((prepare_read (by decide)).trans lhs7)) (reg15 _ _ ((prepare_read (by decide)).trans rhs7)) (put15 _ _)
  let m8 := advanceRegister c.base 7 m7 .x15 (word c.q.peer * word c.q.topics)
  obtain ⟨h7,l8⟩ := l7.writeReg (j:=8) e .x15 (word c.q.peer * word c.q.topics) rfl (by decide) rfl ex7
  have r7 : Recorded c (event c.base 7) m7 m8 := h7.recorded rfl
  have lhs8 : m8.regs.get? .x15 = some (word c.q.peer * word c.q.topics) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have rhs8 : m8.regs.get? .x13 = some (word c.q.topic) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have ex8 := Observed.RISCV64.execute_add (prepared c.base 8 m8) _ (.Regidx 13) (.Regidx 15) (.Regidx 15) _ _
    (reg15 _ _ ((prepare_read (by decide)).trans lhs8)) (reg13 _ _ ((prepare_read (by decide)).trans rhs8)) (put15 _ _)
  let m9 := advanceRegister c.base 8 m8 .x15 (word c.q.peer * word c.q.topics + word c.q.topic)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x15 (word c.q.peer * word c.q.topics + word c.q.topic) rfl (by decide) rfl ex8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  have ex9 := Observed.RISCV64.execute_addi (prepared c.base 9 m9) _ (.Regidx 0) (.Regidx 16) 64 0 rfl (put16 _ _)
  let m10 := advanceRegister c.base 9 m9 .x16 (64#64)
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x16 (64#64) rfl (by decide) rfl ex9
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  have lhs10 : m10.regs.get? .x15 = some (word c.q.peer * word c.q.topics + word c.q.topic) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have rhs10 : m10.regs.get? .x16 = some (64#64) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have ex10 := ShellSize.RISCV64.execute_multiply (prepared c.base 10 m10) (.Regidx 15) (.Regidx 16) (.Regidx 15) _ _ _
    (reg15 _ _ ((prepare_read (by decide)).trans lhs10)) (reg16 _ _ ((prepare_read (by decide)).trans rhs10)) (put15 _ _)
  let m11 := advanceRegister c.base 10 m10 .x15 ((word c.q.peer * word c.q.topics + word c.q.topic) * 64)
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x15 ((word c.q.peer * word c.q.topics + word c.q.topic) * 64) rfl (by decide) rfl ex10
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
  have ptr11 : m11.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have ok11 : c.readable (c.state+1360) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inl rfl)))))⟩
  have read11 : loadWord p m11 (c.state+1360) = word c.q.matrix := by
    have same : m11.mem = (spills c p s).mem := mem
    rw [sameRead p same]
    exact (readField e (.inr (.inr (.inr (.inr (.inl rfl)))))).trans e.inputs.matrix
  let m12 := advanceRegister c.base 11 m11 .x16 (word c.q.matrix)
  obtain ⟨h11,l12⟩ := l11.load (j:=12) (ptr:=c.state) (a:=c.state+1360) (word:=word c.q.matrix) e
    (.Regidx 10) (.Regidx 16) 1360 .x16 id rfl ok11 (e.aligned _ (.inl ok11)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr11)) read11 put16 rfl (by decide) rfl
  have r11 : Recorded c (event c.base 11 (some (c.state+1360,8))) m11 m12 := by
    apply h11.recorded
    change event c.base 11 ((m11.regs.get? .x10).map (fun y => (y + (1360#64),8))) = _
    rw [ptr11]; rfl
  have lhs12 : m12.regs.get? .x15 = some ((word c.q.peer * word c.q.topics + word c.q.topic) * 64) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have rhs12 : m12.regs.get? .x16 = some (word c.q.matrix) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have ex12 := Observed.RISCV64.execute_add (prepared c.base 12 m12) _ (.Regidx 16) (.Regidx 15) (.Regidx 15) _ _
    (reg15 _ _ ((prepare_read (by decide)).trans lhs12)) (reg16 _ _ ((prepare_read (by decide)).trans rhs12)) (put15 _ _)
  let m13 := advanceRegister c.base 12 m12 .x15 (cellOffset c.q)
  obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x15 (cellOffset c.q) rfl (by decide) rfl ex12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  have lhs13 : m13.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have rhs13 : m13.regs.get? .x15 = some (cellOffset c.q) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have ex13 := Observed.RISCV64.execute_add (prepared c.base 13 m13) _ (.Regidx 15) (.Regidx 10) (.Regidx 15) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs13)) (reg15 _ _ ((prepare_read (by decide)).trans rhs13)) (put15 _ _)
  let m14 := advanceRegister c.base 13 m13 .x15 (cell c.state c.q)
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x15 (cell c.state c.q) rfl (by decide) rfl ex13
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  have ex14 := Observed.RISCV64.execute_addi (prepared c.base 14 m14) _ (.Regidx 0) (.Regidx 16) 184 0 rfl (put16 _ _)
  let m15 := advanceRegister c.base 14 m14 .x16 (184#64)
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x16 (184#64) rfl (by decide) rfl ex14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  have lhs15 : m15.regs.get? .x12 = some (word c.q.peer) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have rhs15 : m15.regs.get? .x16 = some (184#64) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have ex15 := ShellSize.RISCV64.execute_multiply (prepared c.base 15 m15) (.Regidx 12) (.Regidx 16) (.Regidx 12) _ _ _
    (reg12 _ _ ((prepare_read (by decide)).trans lhs15)) (reg16 _ _ ((prepare_read (by decide)).trans rhs15)) (put12 _ _)
  let m16 := advanceRegister c.base 15 m15 .x12 (word c.q.peer * 184)
  obtain ⟨h15,l16⟩ := l15.writeReg (j:=16) e .x12 (word c.q.peer * 184) rfl (by decide) rfl ex15
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  have ptr16 : m16.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have ok16 : c.readable (c.state+1328) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))⟩
  have read16 : loadWord p m16 (c.state+1328) = word c.q.peerStart := by
    have same : m16.mem = (spills c p s).mem := mem
    rw [sameRead p same]
    exact (readField e (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))).trans e.inputs.peers
  let m17 := advanceRegister c.base 16 m16 .x16 (word c.q.peerStart)
  obtain ⟨h16,l17⟩ := l16.load (j:=17) (ptr:=c.state) (a:=c.state+1328) (word:=word c.q.peerStart) e
    (.Regidx 10) (.Regidx 16) 1328 .x16 id rfl ok16 (e.aligned _ (.inl ok16)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr16)) read16 put16 rfl (by decide) rfl
  have r16 : Recorded c (event c.base 16 (some (c.state+1328,8))) m16 m17 := by
    apply h16.recorded
    change event c.base 16 ((m16.regs.get? .x10).map (fun y => (y + (1328#64),8))) = _
    rw [ptr16]; rfl
  have lhs17 : m17.regs.get? .x12 = some (word c.q.peer * 184) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have rhs17 : m17.regs.get? .x16 = some (word c.q.peerStart) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have ex17 := Observed.RISCV64.execute_add (prepared c.base 17 m17) _ (.Regidx 16) (.Regidx 12) (.Regidx 16) _ _
    (reg12 _ _ ((prepare_read (by decide)).trans lhs17)) (reg16 _ _ ((prepare_read (by decide)).trans rhs17)) (put16 _ _)
  let m18 := advanceRegister c.base 17 m17 .x16 (peerOffset c.q)
  obtain ⟨h17,l18⟩ := l17.writeReg (j:=18) e .x16 (peerOffset c.q) rfl (by decide) rfl ex17
  have r17 : Recorded c (event c.base 17) m17 m18 := h17.recorded rfl
  have ex18 := Observed.RISCV64.execute_addi (prepared c.base 18 m18) _ (.Regidx 0) (.Regidx 17) 456 0 rfl (put17 _ _)
  let m19 := advanceRegister c.base 18 m18 .x17 (456#64)
  obtain ⟨h18,l19⟩ := l18.writeReg (j:=19) e .x17 (456#64) rfl (by decide) rfl ex18
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  have lhs19 : m19.regs.get? .x13 = some (word c.q.topic) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have rhs19 : m19.regs.get? .x17 = some (456#64) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have ex19 := ShellSize.RISCV64.execute_multiply (prepared c.base 19 m19) (.Regidx 13) (.Regidx 17) (.Regidx 13) _ _ _
    (reg13 _ _ ((prepare_read (by decide)).trans lhs19)) (reg17 _ _ ((prepare_read (by decide)).trans rhs19)) (put13 _ _)
  let m20 := advanceRegister c.base 19 m19 .x13 (word c.q.topic * 456)
  obtain ⟨h19,l20⟩ := l19.writeReg (j:=20) e .x13 (word c.q.topic * 456) rfl (by decide) rfl ex19
  have r19 : Recorded c (event c.base 19) m19 m20 := h19.recorded rfl
  have ptr20 : m20.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have ok20 : c.readable (c.state+1344) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))⟩
  have read20 : loadWord p m20 (c.state+1344) = word c.q.topicStart := by
    have same : m20.mem = (spills c p s).mem := mem
    rw [sameRead p same]
    exact (readField e (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))).trans e.inputs.topics
  let m21 := advanceRegister c.base 20 m20 .x17 (word c.q.topicStart)
  obtain ⟨h20,l21⟩ := l20.load (j:=21) (ptr:=c.state) (a:=c.state+1344) (word:=word c.q.topicStart) e
    (.Regidx 10) (.Regidx 17) 1344 .x17 id rfl ok20 (e.aligned _ (.inl ok20)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr20)) read20 put17 rfl (by decide) rfl
  have r20 : Recorded c (event c.base 20 (some (c.state+1344,8))) m20 m21 := by
    apply h20.recorded
    change event c.base 20 ((m20.regs.get? .x10).map (fun y => (y + (1344#64),8))) = _
    rw [ptr20]; rfl
  have lhs21 : m21.regs.get? .x13 = some (word c.q.topic * 456) := by
    simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have rhs21 : m21.regs.get? .x17 = some (word c.q.topicStart) := by
    simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have ex21 := Observed.RISCV64.execute_add (prepared c.base 21 m21) _ (.Regidx 17) (.Regidx 13) (.Regidx 17) _ _
    (reg13 _ _ ((prepare_read (by decide)).trans lhs21)) (reg17 _ _ ((prepare_read (by decide)).trans rhs21)) (put17 _ _)
  let m22 := advanceRegister c.base 21 m21 .x17 (topicOffset c.q)
  obtain ⟨h21,l22⟩ := l21.writeReg (j:=22) e .x17 (topicOffset c.q) rfl (by decide) rfl ex21
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  have ptr22 : m22.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have ok22 : c.readable (c.input+24) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))⟩
  have read22 : loadWord p m22 (c.input+24) = c.q.duration := by
    have same : m22.mem = (spills c p s).mem := mem
    rw [sameRead p same]
    exact (readField e (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))).trans e.inputs.duration
  let m23 := advanceRegister c.base 22 m22 .x5 (c.q.duration)
  obtain ⟨h22,l23⟩ := l22.load (j:=23) (ptr:=c.input) (a:=c.input+24) (word:=c.q.duration) e
    (.Regidx 11) (.Regidx 5) 24 .x5 id rfl ok22 (e.aligned _ (.inl ok22)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr22)) read22 put5 rfl (by decide) rfl
  have r22 : Recorded c (event c.base 22 (some (c.input+24,8))) m22 m23 := by
    apply h22.recorded
    change event c.base 22 ((m22.regs.get? .x11).map (fun y => (y + (24#64),8))) = _
    rw [ptr22]; rfl
  have ptr23 : m23.regs.get? .x15 = some (cell c.state c.q) := by
    simp (disch := decide) only [m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have ok23 : c.readable (cell c.state c.q+16) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl)))))))))⟩
  have read23 : loadWord p m23 (cell c.state c.q+16) = c.q.previous := by
    have same : m23.mem = (spills c p s).mem := mem
    rw [sameRead p same]
    exact (readField e (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl)))))))))).trans e.inputs.previous
  let m24 := advanceRegister c.base 23 m23 .x12 (c.q.previous)
  obtain ⟨h23,l24⟩ := l23.load (j:=24) (ptr:=cell c.state c.q) (a:=cell c.state c.q+16) (word:=c.q.previous) e
    (.Regidx 15) (.Regidx 12) 16 .x12 id rfl ok23 (e.aligned _ (.inl ok23)) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans ptr23)) read23 put12 rfl (by decide) rfl
  have r23 : Recorded c (event c.base 23 (some (cell c.state c.q+16,8))) m23 m24 := by
    apply h23.recorded
    change event c.base 23 ((m23.regs.get? .x15).map (fun y => (y + (16#64),8))) = _
    rw [ptr23]; rfl
  have lhs24 : m24.regs.get? .x14 = some (c.q.now) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have rhs24 : m24.regs.get? .x5 = some (c.q.duration) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have ex24 := Observed.RISCV64.execute_add (prepared c.base 24 m24) _ (.Regidx 5) (.Regidx 14) (.Regidx 14) _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs24)) (reg5 _ _ ((prepare_read (by decide)).trans rhs24)) (put14 _ _)
  let m25 := advanceRegister c.base 24 m24 .x14 ((c.q.now+c.q.duration))
  obtain ⟨h24,l25⟩ := l24.writeReg (j:=25) e .x14 ((c.q.now+c.q.duration)) rfl (by decide) rfl ex24
  have r24 : Recorded c (event c.base 24) m24 m25 := h24.recorded rfl
  have lhs25 : m25.regs.get? .x14 = some ((c.q.now+c.q.duration)) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have rhs25 : m25.regs.get? .x12 = some (c.q.previous) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have ex25 := ShellRoom.RISCV64.execute_sltu (prepared c.base 25 m25) _ (.Regidx 14) (.Regidx 12) (.Regidx 13) _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs25)) (reg12 _ _ ((prepare_read (by decide)).trans rhs25)) (put13 _ _)
  let m26 := advanceRegister c.base 25 m25 .x13 (ShellRoom.RISCV64.borrow (c.q.now+c.q.duration) c.q.previous)
  obtain ⟨h25,l26⟩ := l25.writeReg (j:=26) e .x13 (ShellRoom.RISCV64.borrow (c.q.now+c.q.duration) c.q.previous) rfl (by decide) rfl ex25
  have r25 : Recorded c (event c.base 25) m25 m26 := h25.recorded rfl
  have rhs26 : m26.regs.get? .x13 = some (ShellRoom.RISCV64.borrow (c.q.now+c.q.duration) c.q.previous) := by
    simp (disch := decide) only [m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have ex26 := Observed.RISCV64.execute_sub (prepared c.base 26 m26) _ (.Regidx 13) (.Regidx 0) (.Regidx 13) _ _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 26 m26) = .ok 0#64 _ from rfl) (reg13 _ _ ((prepare_read (by decide)).trans rhs26)) (put13 _ _)
  let m27 := advanceRegister c.base 26 m26 .x13 ((0 - ShellRoom.RISCV64.borrow (c.q.now+c.q.duration) c.q.previous))
  obtain ⟨h26,l27⟩ := l26.writeReg (j:=27) e .x13 ((0 - ShellRoom.RISCV64.borrow (c.q.now+c.q.duration) c.q.previous)) rfl (by decide) rfl ex26
  have r26 : Recorded c (event c.base 26) m26 m27 := h26.recorded rfl
  have lhs27 : m27.regs.get? .x12 = some (c.q.previous) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have rhs27 : m27.regs.get? .x14 = some ((c.q.now+c.q.duration)) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have ex27 := HeapFree.RISCV64.execute_xor (prepared c.base 27 m27) _ (.Regidx 14) (.Regidx 12) (.Regidx 12) _ _
    (reg12 _ _ ((prepare_read (by decide)).trans lhs27)) (reg14 _ _ ((prepare_read (by decide)).trans rhs27)) (put12 _ _)
  let m28 := advanceRegister c.base 27 m27 .x12 ((c.q.previous ^^^ (c.q.now+c.q.duration)))
  obtain ⟨h27,l28⟩ := l27.writeReg (j:=28) e .x12 ((c.q.previous ^^^ (c.q.now+c.q.duration))) rfl (by decide) rfl ex27
  have r27 : Recorded c (event c.base 27) m27 m28 := h27.recorded rfl
  have lhs28 : m28.regs.get? .x12 = some ((c.q.previous ^^^ (c.q.now+c.q.duration))) := by
    simp (disch := decide) only [m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have rhs28 : m28.regs.get? .x13 = some ((0 - ShellRoom.RISCV64.borrow (c.q.now+c.q.duration) c.q.previous)) := by
    simp (disch := decide) only [m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have ex28 := ShellRoom.RISCV64.execute_and (prepared c.base 28 m28) _ (.Regidx 12) (.Regidx 13) (.Regidx 12) _ _
    (reg12 _ _ ((prepare_read (by decide)).trans lhs28)) (reg13 _ _ ((prepare_read (by decide)).trans rhs28)) (put12 _ _)
  let m29 := advanceRegister c.base 28 m28 .x12 ((c.q.previous ^^^ (c.q.now+c.q.duration)) &&& (0 - ShellRoom.RISCV64.borrow (c.q.now+c.q.duration) c.q.previous))
  obtain ⟨h28,l29⟩ := l28.writeReg (j:=29) e .x12 ((c.q.previous ^^^ (c.q.now+c.q.duration)) &&& (0 - ShellRoom.RISCV64.borrow (c.q.now+c.q.duration) c.q.previous)) rfl (by decide) rfl ex28
  have r28 : Recorded c (event c.base 28) m28 m29 := h28.recorded rfl
  have lhs29 : m29.regs.get? .x12 = some ((c.q.previous ^^^ (c.q.now+c.q.duration)) &&& (0 - ShellRoom.RISCV64.borrow (c.q.now+c.q.duration) c.q.previous)) := by
    simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have rhs29 : m29.regs.get? .x14 = some ((c.q.now+c.q.duration)) := by
    simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]
  have ex29 := HeapFree.RISCV64.execute_xor (prepared c.base 29 m29) _ (.Regidx 14) (.Regidx 12) (.Regidx 12) _ _
    (reg12 _ _ ((prepare_read (by decide)).trans lhs29)) (reg14 _ _ ((prepare_read (by decide)).trans rhs29)) (put12 _ _)
  rw [selectDeadline] at ex29
  let m30 := advanceRegister c.base 29 m29 .x12 (deadline c.q)
  obtain ⟨h29,l30⟩ := l29.writeReg (j:=30) e .x12 (deadline c.q) rfl (by decide) rfl ex29
  have r29 : Recorded c (event c.base 29) m29 m30 := h29.recorded rfl
  refine ⟨m30,r.append (r3 (r4 (r5 (r6 (r7 (r8 (r9 (r10 (r11 (r12 (r13 (r14 (r15 (r16 (r17 (r18 (r19 (r20 (r21 (r22 (r23 (r24 (r25 (r26 (r27 (r28 (r29 (.done _)))))))))))))))))))))))))))),l30,mem,?_,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,advance_other,advance_known,store_other,sp,st,ar]

end Libp2p.PruneTo.RISCV64
