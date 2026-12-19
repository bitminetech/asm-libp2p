import Proofs.ScoreMeshLeaveRISCV64Stage

noncomputable section
namespace Libp2p.ScoreMeshLeave.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 159}
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 18000000

def guardTestTrace (c : Call) : List Observation :=
  [event c.base 2 (some (c.scoring,8)), event c.base 3, event c.base 4 (some (c.topic,8)), event c.base 5, event c.base 6 (some (c.topic+8,8)), event c.base 7, event c.base 8, event c.base 9 (some (c.cell,8)), event c.base 10, event c.base 11, event c.base 12 (some (c.time,8)), event c.base 13 (some (c.cell+8,8)), event c.base 14, event c.base 15 (some (c.topic+408,8)), event c.base 16, event c.base 17 (some (c.cell+32,8)), event c.base 18 (some (c.topic+392,8))]

theorem guardTest (e : Boundary c p s)
    (h : At c p s t 2 (saved c p s) (controls s))
    (a10 : t.regs.get? .x10 = some (c.cell))
    (a11 : t.regs.get? .x11 = some (c.topic))
    (a12 : t.regs.get? .x12 = some (c.time))
    (a13 : t.regs.get? .x13 = some (c.scoring))
    (test3 : BehaviourPenalty.RISCV64.branchTaken .BEQ c.q.scoring 0#64 = false)
    (test5 : BehaviourPenalty.RISCV64.branchTaken .BEQ c.q.used 0#64 = false)
    (test8 : BehaviourPenalty.RISCV64.branchTaken .BEQ (c.q.flags &&& 2#64) 0#64 = false)
    (test11 : BehaviourPenalty.RISCV64.branchTaken .BEQ (c.q.member &&& 2#64) 0#64 = false)
    (test16 : BehaviourPenalty.RISCV64.branchTaken .BGEU c.q.activation (c.q.now - c.q.graft) = false) :
    ∃ u, Segment c.base c.caller t (guardTestTrace c) u ∧
      At c p s u 19 (saved c p s) (controls s) ∧
      u.regs.get? .x10 = some (c.cell) ∧
      u.regs.get? .x13 = some (c.q.threshold) ∧
      u.regs.get? .x14 = some (c.q.deliveries) := by
  obtain ⟨l2,sp,mem,ctl⟩ := h
  let m2 := t
  have p2_13 : m2.regs.get? .x13 = some (c.scoring) := by
    simp (disch := decide) only [m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a11,a12,a13]
  have ok2 : c.readable (c.scoring) 8 := ⟨rfl,.inl (.inl rfl)⟩
  have value2 : loadWord p m2 (c.scoring) = c.q.scoring := by
    rw [sameRead p (show m2.mem = ((saved c p s)).mem from mem)]
    exact (afterSave e _ (.inl rfl)).trans e.inputs.scoringValue
  let m3 := advanceRegister c.base 2 m2 .x5 (c.q.scoring)
  obtain ⟨h2,l3⟩ := l2.load (j:=3) (ptr:=c.scoring) (a:=c.scoring) (word:=c.q.scoring) e
    (.Regidx 13) (.Regidx 5) 0 .x5 id rfl ok2 (alignRead e ok2) (BitVec.add_zero _)
    (reg13 _ _ ((prepare_read (by decide)).trans p2_13)) value2 put5 rfl (by decide) rfl
  have r2 : Recorded c (event c.base 2 (some (c.scoring,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x13).map fun a => (a+0#64,8)) = _
    rw [p2_13]; simp
  have p3_5 : m3.regs.get? .x5 = some (c.q.scoring) := by
    simp (disch := decide) only [m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a11,a12,a13]
  have run3 := (stepBranch (j:=155) (k:=4) e l3 608 (.Regidx 5) (.Regidx 0) .BEQ
    c.q.scoring 0#64 rfl rfl rfl (reg5 _ _ ((prepare_read (by decide)).trans p3_5)) rfl).1
  rw [test3,if_neg (by decide : ¬false = true)] at run3
  let m4 := proceed c.base 3 m3
  obtain ⟨h3,l4⟩ := l3.fall (j:=4) e rfl run3
  have r3 : Recorded c (event c.base 3) m3 m4 := h3.recorded rfl
  have p4_11 : m4.regs.get? .x11 = some (c.topic) := by
    simp (disch := decide) only [m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a11,a12,a13]
  have ok4 : c.readable (c.topic) 8 := ⟨rfl,.inl (.inr (.inl rfl))⟩
  have value4 : loadWord p m4 (c.topic) = c.q.used := by
    rw [sameRead p (show m4.mem = ((saved c p s)).mem from mem)]
    exact (afterSave e _ (.inr (.inl rfl))).trans e.inputs.used
  let m5 := advanceRegister c.base 4 m4 .x5 (c.q.used)
  obtain ⟨h4,l5⟩ := l4.load (j:=5) (ptr:=c.topic) (a:=c.topic) (word:=c.q.used) e
    (.Regidx 11) (.Regidx 5) 0 .x5 id rfl ok4 (alignRead e ok4) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans p4_11)) value4 put5 rfl (by decide) rfl
  have r4 : Recorded c (event c.base 4 (some (c.topic,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x11).map fun a => (a+0#64,8)) = _
    rw [p4_11]; simp
  have p5_5 : m5.regs.get? .x5 = some (c.q.used) := by
    simp (disch := decide) only [m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a11,a12,a13]
  have run5 := (stepBranch (j:=155) (k:=6) e l5 600 (.Regidx 5) (.Regidx 0) .BEQ
    c.q.used 0#64 rfl rfl rfl (reg5 _ _ ((prepare_read (by decide)).trans p5_5)) rfl).1
  rw [test5,if_neg (by decide : ¬false = true)] at run5
  let m6 := proceed c.base 5 m5
  obtain ⟨h5,l6⟩ := l5.fall (j:=6) e rfl run5
  have r5 : Recorded c (event c.base 5) m5 m6 := h5.recorded rfl
  have p6_11 : m6.regs.get? .x11 = some (c.topic) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a11,a12,a13]
  have ok6 : c.readable (c.topic+8) 8 := ⟨rfl,.inl (.inr (.inr (.inl rfl)))⟩
  have value6 : loadWord p m6 (c.topic+8) = c.q.flags := by
    rw [sameRead p (show m6.mem = ((saved c p s)).mem from mem)]
    exact (afterSave e _ (.inr (.inr (.inl rfl)))).trans e.inputs.flags
  let m7 := advanceRegister c.base 6 m6 .x5 (c.q.flags)
  obtain ⟨h6,l7⟩ := l6.load (j:=7) (ptr:=c.topic) (a:=c.topic+8) (word:=c.q.flags) e
    (.Regidx 11) (.Regidx 5) 8 .x5 id rfl ok6 (alignRead e ok6) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p6_11)) value6 put5 rfl (by decide) rfl
  have r6 : Recorded c (event c.base 6 (some (c.topic+8,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x11).map fun a => (a+8#64,8)) = _
    rw [p6_11]; rfl
  have p7_5 : m7.regs.get? .x5 = some (c.q.flags) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a11,a12,a13]
  have ex7 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 7 m7) _ (.Regidx 5) (.Regidx 5) .ANDI c.q.flags 2
    (reg5 _ _ ((prepare_read (by decide)).trans p7_5)) (put5 _ _)
  let m8 := advanceRegister c.base 7 m7 .x5 (c.q.flags &&& 2#64)
  obtain ⟨h7,l8⟩ := l7.writeReg (j:=8) e .x5 (c.q.flags &&& 2#64) rfl (by decide) rfl ex7
  have r7 : Recorded c (event c.base 7) m7 m8 := h7.recorded rfl
  have p8_5 : m8.regs.get? .x5 = some ((c.q.flags &&& 2#64)) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a11,a12,a13]
  have run8 := (stepBranch (j:=155) (k:=9) e l8 588 (.Regidx 5) (.Regidx 0) .BEQ
    (c.q.flags &&& 2#64) 0#64 rfl rfl rfl (reg5 _ _ ((prepare_read (by decide)).trans p8_5)) rfl).1
  rw [test8,if_neg (by decide : ¬false = true)] at run8
  let m9 := proceed c.base 8 m8
  obtain ⟨h8,l9⟩ := l8.fall (j:=9) e rfl run8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  have p9_10 : m9.regs.get? .x10 = some (c.cell) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a11,a12,a13]
  have ok9 : c.readable (c.cell) 8 := ⟨rfl,.inl (.inr (.inr (.inr (.inl rfl))))⟩
  have value9 : loadWord p m9 (c.cell) = c.q.member := by
    rw [sameRead p (show m9.mem = ((saved c p s)).mem from mem)]
    exact (afterSave e _ (.inr (.inr (.inr (.inl rfl))))).trans e.inputs.member
  let m10 := advanceRegister c.base 9 m9 .x5 (c.q.member)
  obtain ⟨h9,l10⟩ := l9.load (j:=10) (ptr:=c.cell) (a:=c.cell) (word:=c.q.member) e
    (.Regidx 10) (.Regidx 5) 0 .x5 id rfl ok9 (alignRead e ok9) (BitVec.add_zero _)
    (reg10 _ _ ((prepare_read (by decide)).trans p9_10)) value9 put5 rfl (by decide) rfl
  have r9 : Recorded c (event c.base 9 (some (c.cell,8))) m9 m10 := by
    apply h9.recorded
    change event c.base 9 ((m9.regs.get? .x10).map fun a => (a+0#64,8)) = _
    rw [p9_10]; simp
  have p10_5 : m10.regs.get? .x5 = some (c.q.member) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a11,a12,a13]
  have ex10 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 10 m10) _ (.Regidx 5) (.Regidx 5) .ANDI c.q.member 2
    (reg5 _ _ ((prepare_read (by decide)).trans p10_5)) (put5 _ _)
  let m11 := advanceRegister c.base 10 m10 .x5 (c.q.member &&& 2#64)
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x5 (c.q.member &&& 2#64) rfl (by decide) rfl ex10
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
  have p11_5 : m11.regs.get? .x5 = some ((c.q.member &&& 2#64)) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a11,a12,a13]
  have run11 := (stepBranch (j:=155) (k:=12) e l11 576 (.Regidx 5) (.Regidx 0) .BEQ
    (c.q.member &&& 2#64) 0#64 rfl rfl rfl (reg5 _ _ ((prepare_read (by decide)).trans p11_5)) rfl).1
  rw [test11,if_neg (by decide : ¬false = true)] at run11
  let m12 := proceed c.base 11 m11
  obtain ⟨h11,l12⟩ := l11.fall (j:=12) e rfl run11
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  have p12_12 : m12.regs.get? .x12 = some (c.time) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a11,a12,a13]
  have ok12 : c.readable (c.time) 8 := ⟨rfl,.inl (.inr (.inr (.inr (.inr (.inl rfl)))))⟩
  have value12 : loadWord p m12 (c.time) = c.q.now := by
    rw [sameRead p (show m12.mem = ((saved c p s)).mem from mem)]
    exact (afterSave e _ (.inr (.inr (.inr (.inr (.inl rfl)))))).trans e.inputs.now
  let m13 := advanceRegister c.base 12 m12 .x5 (c.q.now)
  obtain ⟨h12,l13⟩ := l12.load (j:=13) (ptr:=c.time) (a:=c.time) (word:=c.q.now) e
    (.Regidx 12) (.Regidx 5) 0 .x5 id rfl ok12 (alignRead e ok12) (BitVec.add_zero _)
    (reg12 _ _ ((prepare_read (by decide)).trans p12_12)) value12 put5 rfl (by decide) rfl
  have r12 : Recorded c (event c.base 12 (some (c.time,8))) m12 m13 := by
    apply h12.recorded
    change event c.base 12 ((m12.regs.get? .x12).map fun a => (a+0#64,8)) = _
    rw [p12_12]; simp
  have p13_10 : m13.regs.get? .x10 = some (c.cell) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a11,a12,a13]
  have ok13 : c.readable (c.cell+8) 8 := ⟨rfl,.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))⟩
  have value13 : loadWord p m13 (c.cell+8) = c.q.graft := by
    rw [sameRead p (show m13.mem = ((saved c p s)).mem from mem)]
    exact (afterSave e _ (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))).trans e.inputs.graft
  let m14 := advanceRegister c.base 13 m13 .x6 (c.q.graft)
  obtain ⟨h13,l14⟩ := l13.load (j:=14) (ptr:=c.cell) (a:=c.cell+8) (word:=c.q.graft) e
    (.Regidx 10) (.Regidx 6) 8 .x6 id rfl ok13 (alignRead e ok13) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p13_10)) value13 put6 rfl (by decide) rfl
  have r13 : Recorded c (event c.base 13 (some (c.cell+8,8))) m13 m14 := by
    apply h13.recorded
    change event c.base 13 ((m13.regs.get? .x10).map fun a => (a+8#64,8)) = _
    rw [p13_10]; rfl
  have p14_5 : m14.regs.get? .x5 = some (c.q.now) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a11,a12,a13]
  have p14_6 : m14.regs.get? .x6 = some (c.q.graft) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a11,a12,a13]
  have ex14 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 14 m14) _ (.Regidx 5) (.Regidx 6) (.Regidx 5) .SUB c.q.now c.q.graft
    (reg5 _ _ ((prepare_read (by decide)).trans p14_5)) (reg6 _ _ ((prepare_read (by decide)).trans p14_6)) (put5 _ _)
  let m15 := advanceRegister c.base 14 m14 .x5 (c.q.now - c.q.graft)
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x5 (c.q.now - c.q.graft) rfl (by decide) rfl ex14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  have p15_11 : m15.regs.get? .x11 = some (c.topic) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a11,a12,a13]
  have ok15 : c.readable (c.topic+408) 8 := ⟨rfl,.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))⟩
  have value15 : loadWord p m15 (c.topic+408) = c.q.activation := by
    rw [sameRead p (show m15.mem = ((saved c p s)).mem from mem)]
    exact (afterSave e _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))).trans e.inputs.activation
  let m16 := advanceRegister c.base 15 m15 .x6 (c.q.activation)
  obtain ⟨h15,l16⟩ := l15.load (j:=16) (ptr:=c.topic) (a:=c.topic+408) (word:=c.q.activation) e
    (.Regidx 11) (.Regidx 6) 408 .x6 id rfl ok15 (alignRead e ok15) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p15_11)) value15 put6 rfl (by decide) rfl
  have r15 : Recorded c (event c.base 15 (some (c.topic+408,8))) m15 m16 := by
    apply h15.recorded
    change event c.base 15 ((m15.regs.get? .x11).map fun a => (a+408#64,8)) = _
    rw [p15_11]; rfl
  have p16_6 : m16.regs.get? .x6 = some (c.q.activation) := by
    simp (disch := decide) only [m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a11,a12,a13]
  have p16_5 : m16.regs.get? .x5 = some ((c.q.now - c.q.graft)) := by
    simp (disch := decide) only [m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a11,a12,a13]
  have run16 := (stepBranch (j:=155) (k:=17) e l16 556 (.Regidx 6) (.Regidx 5) .BGEU
    c.q.activation (c.q.now - c.q.graft) rfl rfl rfl (reg6 _ _ ((prepare_read (by decide)).trans p16_6)) (reg5 _ _ ((prepare_read (by decide)).trans p16_5))).1
  rw [test16,if_neg (by decide : ¬false = true)] at run16
  let m17 := proceed c.base 16 m16
  obtain ⟨h16,l17⟩ := l16.fall (j:=17) e rfl run16
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  have p17_10 : m17.regs.get? .x10 = some (c.cell) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a11,a12,a13]
  have ok17 : c.readable (c.cell+32) 8 := ⟨rfl,.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))⟩
  have value17 : loadWord p m17 (c.cell+32) = c.q.deliveries := by
    rw [sameRead p (show m17.mem = ((saved c p s)).mem from mem)]
    exact (afterSave e _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))).trans e.inputs.deliveries
  let m18 := advanceRegister c.base 17 m17 .x14 (c.q.deliveries)
  obtain ⟨h17,l18⟩ := l17.load (j:=18) (ptr:=c.cell) (a:=c.cell+32) (word:=c.q.deliveries) e
    (.Regidx 10) (.Regidx 14) 32 .x14 id rfl ok17 (alignRead e ok17) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p17_10)) value17 put14 rfl (by decide) rfl
  have r17 : Recorded c (event c.base 17 (some (c.cell+32,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x10).map fun a => (a+32#64,8)) = _
    rw [p17_10]; rfl
  have p18_11 : m18.regs.get? .x11 = some (c.topic) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a11,a12,a13]
  have ok18 : c.readable (c.topic+392) 8 := ⟨rfl,.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))⟩
  have value18 : loadWord p m18 (c.topic+392) = c.q.threshold := by
    rw [sameRead p (show m18.mem = ((saved c p s)).mem from mem)]
    exact (afterSave e _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))).trans e.inputs.threshold
  let m19 := advanceRegister c.base 18 m18 .x13 (c.q.threshold)
  obtain ⟨h18,l19⟩ := l18.load (j:=19) (ptr:=c.topic) (a:=c.topic+392) (word:=c.q.threshold) e
    (.Regidx 11) (.Regidx 13) 392 .x13 id rfl ok18 (alignRead e ok18) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p18_11)) value18 put13 rfl (by decide) rfl
  have r18 : Recorded c (event c.base 18 (some (c.topic+392,8))) m18 m19 := by
    apply h18.recorded
    change event c.base 18 ((m18.regs.get? .x11).map fun a => (a+392#64,8)) = _
    rw [p18_11]; rfl
  refine ⟨m19,r2 (r3 (r4 (r5 (r6 (r7 (r8 (r9 (r10 (r11 (r12 (r13 (r14 (r15 (r16 (r17 (r18 (.done _))))))))))))))))),⟨l19,?_,mem,?_⟩,?_,?_,?_⟩
  all_goals simp (disch := decide) only [controls,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a11,a12,a13] <;> first | exact ctl | rfl

end Libp2p.ScoreMeshLeave.RISCV64
