import Proofs.MeshAddRISCV64Start
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps
import Proofs.BehaviourPenaltyRISCV64Retire
noncomputable section
namespace Libp2p.MeshAdd.RISCV64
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
  live : Live c p s t 26
  mem : t.mem = (spills c p s).mem
  x10 : t.regs.get? .x10 = some (c.state)
  x11 : t.regs.get? .x11 = some (c.input)
  x2 : t.regs.get? .x2 = some (c.frame)
  x12 : t.regs.get? .x12 = some (topicSlot c.state c.q)
  x13 : t.regs.get? .x13 = some (c.q.membership ||| 2)
  x14 : t.regs.get? .x14 = some (c.q.now)
  x15 : t.regs.get? .x15 = some (cell c.state c.q)
  x16 : t.regs.get? .x16 = some (peerOffset c.q)
  x17 : t.regs.get? .x17 = some (topicOffset c.q)
  x5 : t.regs.get? .x5 = some (c.q.mesh+1)

theorem compute (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (initial c ++ calculate c) u ∧ Ready c p s u := by
  obtain ⟨m2,r,l2,sp,st,ar,mem⟩ := start e
  have ptr2 : m2.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,sp,st,ar]
  have ok2 : c.readable (c.input) 8 := ⟨rfl,.inr (.inl rfl)⟩
  have read2 : loadWord p m2 (c.input) = word c.q.peer := by
    have same : m2.mem = (spills c p s).mem := mem
    rw [sameRead p same]
    exact (readField e (.inl rfl)).trans e.inputs.peer
  let m3 := advanceRegister c.base 2 m2 .x12 (word c.q.peer)
  obtain ⟨h2,l3⟩ := l2.load (j:=3) (ptr:=c.input) (a:=c.input) (word:=word c.q.peer) e
    (.Regidx 11) (.Regidx 12) 0 .x12 id rfl ok2 (e.aligned _ (.inl ok2)) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans ptr2)) read2 put12 rfl (by decide) rfl
  have r2 : Recorded c (event c.base 2 (some (c.input,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x11).map (fun y => (y + (0#64),8))) = _
    rw [ptr2]; simp
  have ptr3 : m3.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m3,advance_other,advance_known,store_other,sp,st,ar]
  have ok3 : c.readable (c.input+8) 8 := ⟨rfl,.inr (.inr (.inl rfl))⟩
  have read3 : loadWord p m3 (c.input+8) = word c.q.topic := by
    have same : m3.mem = (spills c p s).mem := mem
    rw [sameRead p same]
    exact (readField e (.inr (.inl rfl))).trans e.inputs.topic
  let m4 := advanceRegister c.base 3 m3 .x13 (word c.q.topic)
  obtain ⟨h3,l4⟩ := l3.load (j:=4) (ptr:=c.input) (a:=c.input+8) (word:=word c.q.topic) e
    (.Regidx 11) (.Regidx 13) 8 .x13 id rfl ok3 (e.aligned _ (.inl ok3)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr3)) read3 put13 rfl (by decide) rfl
  have r3 : Recorded c (event c.base 3 (some (c.input+8,8))) m3 m4 := by
    apply h3.recorded
    change event c.base 3 ((m3.regs.get? .x11).map (fun y => (y + (8#64),8))) = _
    rw [ptr3]; rfl
  have ptr4 : m4.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have ok4 : c.readable (c.input+16) 8 := ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩
  have read4 : loadWord p m4 (c.input+16) = c.q.now := by
    have same : m4.mem = (spills c p s).mem := mem
    rw [sameRead p same]
    exact (readField e (.inr (.inr (.inl rfl)))).trans e.inputs.now
  let m5 := advanceRegister c.base 4 m4 .x14 (c.q.now)
  obtain ⟨h4,l5⟩ := l4.load (j:=5) (ptr:=c.input) (a:=c.input+16) (word:=c.q.now) e
    (.Regidx 11) (.Regidx 14) 16 .x14 id rfl ok4 (e.aligned _ (.inl ok4)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr4)) read4 put14 rfl (by decide) rfl
  have r4 : Recorded c (event c.base 4 (some (c.input+16,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x11).map (fun y => (y + (16#64),8))) = _
    rw [ptr4]; rfl
  have ptr5 : m5.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have ok5 : c.readable (c.state+1352) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inl rfl))))⟩
  have read5 : loadWord p m5 (c.state+1352) = word c.q.topics := by
    have same : m5.mem = (spills c p s).mem := mem
    rw [sameRead p same]
    exact (readField e (.inr (.inr (.inr (.inl rfl))))).trans e.inputs.count
  let m6 := advanceRegister c.base 5 m5 .x15 (word c.q.topics)
  obtain ⟨h5,l6⟩ := l5.load (j:=6) (ptr:=c.state) (a:=c.state+1352) (word:=word c.q.topics) e
    (.Regidx 10) (.Regidx 15) 1352 .x15 id rfl ok5 (e.aligned _ (.inl ok5)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr5)) read5 put15 rfl (by decide) rfl
  have r5 : Recorded c (event c.base 5 (some (c.state+1352,8))) m5 m6 := by
    apply h5.recorded
    change event c.base 5 ((m5.regs.get? .x10).map (fun y => (y + (1352#64),8))) = _
    rw [ptr5]; rfl
  have lhs6 : m6.regs.get? .x12 = some (word c.q.peer) := by
    simp (disch := decide) only [m6,m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have rhs6 : m6.regs.get? .x15 = some (word c.q.topics) := by
    simp (disch := decide) only [m6,m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have ex6 := ShellSize.RISCV64.execute_multiply (prepared c.base 6 m6) (.Regidx 12) (.Regidx 15) (.Regidx 15) _ _ _
    (reg12 _ _ ((prepare_read (by decide)).trans lhs6)) (reg15 _ _ ((prepare_read (by decide)).trans rhs6)) (put15 _ _)
  let m7 := advanceRegister c.base 6 m6 .x15 (word c.q.peer * word c.q.topics)
  obtain ⟨h6,l7⟩ := l6.writeReg (j:=7) e .x15 (word c.q.peer * word c.q.topics) rfl (by decide) rfl ex6
  have r6 : Recorded c (event c.base 6) m6 m7 := h6.recorded rfl
  have lhs7 : m7.regs.get? .x15 = some (word c.q.peer * word c.q.topics) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have rhs7 : m7.regs.get? .x13 = some (word c.q.topic) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have ex7 := Observed.RISCV64.execute_add (prepared c.base 7 m7) _ (.Regidx 13) (.Regidx 15) (.Regidx 15) _ _
    (reg15 _ _ ((prepare_read (by decide)).trans lhs7)) (reg13 _ _ ((prepare_read (by decide)).trans rhs7)) (put15 _ _)
  let m8 := advanceRegister c.base 7 m7 .x15 (word c.q.peer * word c.q.topics + word c.q.topic)
  obtain ⟨h7,l8⟩ := l7.writeReg (j:=8) e .x15 (word c.q.peer * word c.q.topics + word c.q.topic) rfl (by decide) rfl ex7
  have r7 : Recorded c (event c.base 7) m7 m8 := h7.recorded rfl
  have ex8 := Observed.RISCV64.execute_addi (prepared c.base 8 m8) _ (.Regidx 0) (.Regidx 16) 64 0 rfl (put16 _ _)
  let m9 := advanceRegister c.base 8 m8 .x16 (64#64)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x16 (64#64) rfl (by decide) rfl ex8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  have lhs9 : m9.regs.get? .x15 = some (word c.q.peer * word c.q.topics + word c.q.topic) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have rhs9 : m9.regs.get? .x16 = some (64#64) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have ex9 := ShellSize.RISCV64.execute_multiply (prepared c.base 9 m9) (.Regidx 15) (.Regidx 16) (.Regidx 15) _ _ _
    (reg15 _ _ ((prepare_read (by decide)).trans lhs9)) (reg16 _ _ ((prepare_read (by decide)).trans rhs9)) (put15 _ _)
  let m10 := advanceRegister c.base 9 m9 .x15 ((word c.q.peer * word c.q.topics + word c.q.topic) * 64)
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x15 ((word c.q.peer * word c.q.topics + word c.q.topic) * 64) rfl (by decide) rfl ex9
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  have ptr10 : m10.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have ok10 : c.readable (c.state+1360) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inl rfl)))))⟩
  have read10 : loadWord p m10 (c.state+1360) = word c.q.matrix := by
    have same : m10.mem = (spills c p s).mem := mem
    rw [sameRead p same]
    exact (readField e (.inr (.inr (.inr (.inr (.inl rfl)))))).trans e.inputs.matrix
  let m11 := advanceRegister c.base 10 m10 .x16 (word c.q.matrix)
  obtain ⟨h10,l11⟩ := l10.load (j:=11) (ptr:=c.state) (a:=c.state+1360) (word:=word c.q.matrix) e
    (.Regidx 10) (.Regidx 16) 1360 .x16 id rfl ok10 (e.aligned _ (.inl ok10)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr10)) read10 put16 rfl (by decide) rfl
  have r10 : Recorded c (event c.base 10 (some (c.state+1360,8))) m10 m11 := by
    apply h10.recorded
    change event c.base 10 ((m10.regs.get? .x10).map (fun y => (y + (1360#64),8))) = _
    rw [ptr10]; rfl
  have lhs11 : m11.regs.get? .x15 = some ((word c.q.peer * word c.q.topics + word c.q.topic) * 64) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have rhs11 : m11.regs.get? .x16 = some (word c.q.matrix) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have ex11 := Observed.RISCV64.execute_add (prepared c.base 11 m11) _ (.Regidx 16) (.Regidx 15) (.Regidx 15) _ _
    (reg15 _ _ ((prepare_read (by decide)).trans lhs11)) (reg16 _ _ ((prepare_read (by decide)).trans rhs11)) (put15 _ _)
  let m12 := advanceRegister c.base 11 m11 .x15 (cellOffset c.q)
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=12) e .x15 (cellOffset c.q) rfl (by decide) rfl ex11
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  have lhs12 : m12.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have rhs12 : m12.regs.get? .x15 = some (cellOffset c.q) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have ex12 := Observed.RISCV64.execute_add (prepared c.base 12 m12) _ (.Regidx 15) (.Regidx 10) (.Regidx 15) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs12)) (reg15 _ _ ((prepare_read (by decide)).trans rhs12)) (put15 _ _)
  let m13 := advanceRegister c.base 12 m12 .x15 (cell c.state c.q)
  obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x15 (cell c.state c.q) rfl (by decide) rfl ex12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  have ex13 := Observed.RISCV64.execute_addi (prepared c.base 13 m13) _ (.Regidx 0) (.Regidx 16) 184 0 rfl (put16 _ _)
  let m14 := advanceRegister c.base 13 m13 .x16 (184#64)
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x16 (184#64) rfl (by decide) rfl ex13
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  have lhs14 : m14.regs.get? .x12 = some (word c.q.peer) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have rhs14 : m14.regs.get? .x16 = some (184#64) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have ex14 := ShellSize.RISCV64.execute_multiply (prepared c.base 14 m14) (.Regidx 12) (.Regidx 16) (.Regidx 12) _ _ _
    (reg12 _ _ ((prepare_read (by decide)).trans lhs14)) (reg16 _ _ ((prepare_read (by decide)).trans rhs14)) (put12 _ _)
  let m15 := advanceRegister c.base 14 m14 .x12 (word c.q.peer * 184)
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x12 (word c.q.peer * 184) rfl (by decide) rfl ex14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  have ptr15 : m15.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have ok15 : c.readable (c.state+1328) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))⟩
  have read15 : loadWord p m15 (c.state+1328) = word c.q.peerStart := by
    have same : m15.mem = (spills c p s).mem := mem
    rw [sameRead p same]
    exact (readField e (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))).trans e.inputs.peers
  let m16 := advanceRegister c.base 15 m15 .x16 (word c.q.peerStart)
  obtain ⟨h15,l16⟩ := l15.load (j:=16) (ptr:=c.state) (a:=c.state+1328) (word:=word c.q.peerStart) e
    (.Regidx 10) (.Regidx 16) 1328 .x16 id rfl ok15 (e.aligned _ (.inl ok15)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr15)) read15 put16 rfl (by decide) rfl
  have r15 : Recorded c (event c.base 15 (some (c.state+1328,8))) m15 m16 := by
    apply h15.recorded
    change event c.base 15 ((m15.regs.get? .x10).map (fun y => (y + (1328#64),8))) = _
    rw [ptr15]; rfl
  have lhs16 : m16.regs.get? .x12 = some (word c.q.peer * 184) := by
    simp (disch := decide) only [m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have rhs16 : m16.regs.get? .x16 = some (word c.q.peerStart) := by
    simp (disch := decide) only [m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have ex16 := Observed.RISCV64.execute_add (prepared c.base 16 m16) _ (.Regidx 16) (.Regidx 12) (.Regidx 16) _ _
    (reg12 _ _ ((prepare_read (by decide)).trans lhs16)) (reg16 _ _ ((prepare_read (by decide)).trans rhs16)) (put16 _ _)
  let m17 := advanceRegister c.base 16 m16 .x16 (peerOffset c.q)
  obtain ⟨h16,l17⟩ := l16.writeReg (j:=17) e .x16 (peerOffset c.q) rfl (by decide) rfl ex16
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  have ex17 := Observed.RISCV64.execute_addi (prepared c.base 17 m17) _ (.Regidx 0) (.Regidx 17) 456 0 rfl (put17 _ _)
  let m18 := advanceRegister c.base 17 m17 .x17 (456#64)
  obtain ⟨h17,l18⟩ := l17.writeReg (j:=18) e .x17 (456#64) rfl (by decide) rfl ex17
  have r17 : Recorded c (event c.base 17) m17 m18 := h17.recorded rfl
  have lhs18 : m18.regs.get? .x13 = some (word c.q.topic) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have rhs18 : m18.regs.get? .x17 = some (456#64) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have ex18 := ShellSize.RISCV64.execute_multiply (prepared c.base 18 m18) (.Regidx 13) (.Regidx 17) (.Regidx 13) _ _ _
    (reg13 _ _ ((prepare_read (by decide)).trans lhs18)) (reg17 _ _ ((prepare_read (by decide)).trans rhs18)) (put13 _ _)
  let m19 := advanceRegister c.base 18 m18 .x13 (word c.q.topic * 456)
  obtain ⟨h18,l19⟩ := l18.writeReg (j:=19) e .x13 (word c.q.topic * 456) rfl (by decide) rfl ex18
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  have ptr19 : m19.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have ok19 : c.readable (c.state+1344) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))⟩
  have read19 : loadWord p m19 (c.state+1344) = word c.q.topicStart := by
    have same : m19.mem = (spills c p s).mem := mem
    rw [sameRead p same]
    exact (readField e (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))).trans e.inputs.topics
  let m20 := advanceRegister c.base 19 m19 .x17 (word c.q.topicStart)
  obtain ⟨h19,l20⟩ := l19.load (j:=20) (ptr:=c.state) (a:=c.state+1344) (word:=word c.q.topicStart) e
    (.Regidx 10) (.Regidx 17) 1344 .x17 id rfl ok19 (e.aligned _ (.inl ok19)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr19)) read19 put17 rfl (by decide) rfl
  have r19 : Recorded c (event c.base 19 (some (c.state+1344,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x10).map (fun y => (y + (1344#64),8))) = _
    rw [ptr19]; rfl
  have lhs20 : m20.regs.get? .x13 = some (word c.q.topic * 456) := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have rhs20 : m20.regs.get? .x17 = some (word c.q.topicStart) := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have ex20 := Observed.RISCV64.execute_add (prepared c.base 20 m20) _ (.Regidx 17) (.Regidx 13) (.Regidx 17) _ _
    (reg13 _ _ ((prepare_read (by decide)).trans lhs20)) (reg17 _ _ ((prepare_read (by decide)).trans rhs20)) (put17 _ _)
  let m21 := advanceRegister c.base 20 m20 .x17 (topicOffset c.q)
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x17 (topicOffset c.q) rfl (by decide) rfl ex20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  have lhs21 : m21.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have rhs21 : m21.regs.get? .x17 = some (topicOffset c.q) := by
    simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have ex21 := Observed.RISCV64.execute_add (prepared c.base 21 m21) _ (.Regidx 17) (.Regidx 10) (.Regidx 12) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs21)) (reg17 _ _ ((prepare_read (by decide)).trans rhs21)) (put12 _ _)
  let m22 := advanceRegister c.base 21 m21 .x12 (topicSlot c.state c.q)
  obtain ⟨h21,l22⟩ := l21.writeReg (j:=22) e .x12 (topicSlot c.state c.q) rfl (by decide) rfl ex21
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  have ptr22 : m22.regs.get? .x15 = some (cell c.state c.q) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have ok22 : c.readable (cell c.state c.q) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))⟩
  have read22 : loadWord p m22 (cell c.state c.q) = c.q.membership := by
    have same : m22.mem = (spills c p s).mem := mem
    rw [sameRead p same]
    exact (readField e (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))).trans e.inputs.flags
  let m23 := advanceRegister c.base 22 m22 .x13 (c.q.membership)
  obtain ⟨h22,l23⟩ := l22.load (j:=23) (ptr:=cell c.state c.q) (a:=cell c.state c.q) (word:=c.q.membership) e
    (.Regidx 15) (.Regidx 13) 0 .x13 id rfl ok22 (e.aligned _ (.inl ok22)) (BitVec.add_zero _)
    (reg15 _ _ ((prepare_read (by decide)).trans ptr22)) read22 put13 rfl (by decide) rfl
  have r22 : Recorded c (event c.base 22 (some (cell c.state c.q,8))) m22 m23 := by
    apply h22.recorded
    change event c.base 22 ((m22.regs.get? .x15).map (fun y => (y + (0#64),8))) = _
    rw [ptr22]; simp
  have lhs23 : m23.regs.get? .x13 = some (c.q.membership) := by
    simp (disch := decide) only [m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have ex23 := BehaviourPenalty.RISCV64.execute_ori (prepared c.base 23 m23) _ (.Regidx 13) (.Regidx 13) 2 _ (reg13 _ _ ((prepare_read (by decide)).trans lhs23)) (put13 _ _)
  let m24 := advanceRegister c.base 23 m23 .x13 (c.q.membership ||| 2)
  obtain ⟨h23,l24⟩ := l23.writeReg (j:=24) e .x13 (c.q.membership ||| 2) rfl (by decide) rfl ex23
  have r23 : Recorded c (event c.base 23) m23 m24 := h23.recorded rfl
  have ptr24 : m24.regs.get? .x12 = some (topicSlot c.state c.q) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have ok24 : c.readable (topicSlot c.state c.q+288) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl)))))))))⟩
  have read24 : loadWord p m24 (topicSlot c.state c.q+288) = c.q.mesh := by
    have same : m24.mem = (spills c p s).mem := mem
    rw [sameRead p same]
    exact (readField e (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl)))))))))).trans e.inputs.mesh
  let m25 := advanceRegister c.base 24 m24 .x5 (c.q.mesh)
  obtain ⟨h24,l25⟩ := l24.load (j:=25) (ptr:=topicSlot c.state c.q) (a:=topicSlot c.state c.q+288) (word:=c.q.mesh) e
    (.Regidx 12) (.Regidx 5) 288 .x5 id rfl ok24 (e.aligned _ (.inl ok24)) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans ptr24)) read24 put5 rfl (by decide) rfl
  have r24 : Recorded c (event c.base 24 (some (topicSlot c.state c.q+288,8))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x12).map (fun y => (y + (288#64),8))) = _
    rw [ptr24]; rfl
  have lhs25 : m25.regs.get? .x5 = some (c.q.mesh) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]
  have ex25 := Observed.RISCV64.execute_addi (prepared c.base 25 m25) _ (.Regidx 5) (.Regidx 5) 1 _ (reg5 _ _ ((prepare_read (by decide)).trans lhs25)) (put5 _ _)
  let m26 := advanceRegister c.base 25 m25 .x5 (c.q.mesh+1)
  obtain ⟨h25,l26⟩ := l25.writeReg (j:=26) e .x5 (c.q.mesh+1) rfl (by decide) rfl ex25
  have r25 : Recorded c (event c.base 25) m25 m26 := h25.recorded rfl
  refine ⟨m26,r.append (r2 (r3 (r4 (r5 (r6 (r7 (r8 (r9 (r10 (r11 (r12 (r13 (r14 (r15 (r16 (r17 (r18 (r19 (r20 (r21 (r22 (r23 (r24 (r25 (.done _))))))))))))))))))))))))),l26,mem,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  all_goals simp (disch := decide) only [m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,advance_other,advance_known,store_other,sp,st,ar]

end Libp2p.MeshAdd.RISCV64
