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

def guardAbsentTrace (c : Call) : List Observation :=
  [event c.base 2 (some (c.scoring,8)), event c.base 3, event c.base 4 (some (c.topic,8)), event c.base 5, event c.base 6 (some (c.topic+8,8)), event c.base 7, event c.base 8]

theorem guardAbsent (e : Boundary c p s)
    (h : At c p s t 2 (saved c p s) (controls s))
    (a11 : t.regs.get? .x11 = some (c.topic))
    (a13 : t.regs.get? .x13 = some (c.scoring))
    (test3 : BehaviourPenalty.RISCV64.branchTaken .BEQ c.q.scoring 0#64 = false)
    (test5 : BehaviourPenalty.RISCV64.branchTaken .BEQ c.q.used 0#64 = false)
    (test8 : BehaviourPenalty.RISCV64.branchTaken .BEQ (c.q.flags &&& 2#64) 0#64 = true) :
    ∃ u, Segment c.base c.caller t (guardAbsentTrace c) u ∧
      At c p s u 155 (saved c p s) (controls s) := by
  obtain ⟨l2,sp,mem,ctl⟩ := h
  let m2 := t
  have p2_13 : m2.regs.get? .x13 = some (c.scoring) := by
    simp (disch := decide) only [m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a11,a13]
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
    simp (disch := decide) only [m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a11,a13]
  have run3 := (stepBranch (j:=155) (k:=4) e l3 608 (.Regidx 5) (.Regidx 0) .BEQ
    c.q.scoring 0#64 rfl rfl rfl (reg5 _ _ ((prepare_read (by decide)).trans p3_5)) rfl).1
  rw [test3,if_neg (by decide : ¬false = true)] at run3
  let m4 := proceed c.base 3 m3
  obtain ⟨h3,l4⟩ := l3.fall (j:=4) e rfl run3
  have r3 : Recorded c (event c.base 3) m3 m4 := h3.recorded rfl
  have p4_11 : m4.regs.get? .x11 = some (c.topic) := by
    simp (disch := decide) only [m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a11,a13]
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
    simp (disch := decide) only [m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a11,a13]
  have run5 := (stepBranch (j:=155) (k:=6) e l5 600 (.Regidx 5) (.Regidx 0) .BEQ
    c.q.used 0#64 rfl rfl rfl (reg5 _ _ ((prepare_read (by decide)).trans p5_5)) rfl).1
  rw [test5,if_neg (by decide : ¬false = true)] at run5
  let m6 := proceed c.base 5 m5
  obtain ⟨h5,l6⟩ := l5.fall (j:=6) e rfl run5
  have r5 : Recorded c (event c.base 5) m5 m6 := h5.recorded rfl
  have p6_11 : m6.regs.get? .x11 = some (c.topic) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a11,a13]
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
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a11,a13]
  have ex7 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 7 m7) _ (.Regidx 5) (.Regidx 5) .ANDI c.q.flags 2
    (reg5 _ _ ((prepare_read (by decide)).trans p7_5)) (put5 _ _)
  let m8 := advanceRegister c.base 7 m7 .x5 (c.q.flags &&& 2#64)
  obtain ⟨h7,l8⟩ := l7.writeReg (j:=8) e .x5 (c.q.flags &&& 2#64) rfl (by decide) rfl ex7
  have r7 : Recorded c (event c.base 7) m7 m8 := h7.recorded rfl
  have p8_5 : m8.regs.get? .x5 = some ((c.q.flags &&& 2#64)) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a11,a13]
  have run8 := (stepBranch (j:=155) (k:=9) e l8 588 (.Regidx 5) (.Regidx 0) .BEQ
    (c.q.flags &&& 2#64) 0#64 rfl rfl rfl (reg5 _ _ ((prepare_read (by decide)).trans p8_5)) rfl).1
  rw [test8,if_pos rfl] at run8
  let m155 := redirect c.base 8 155 m8
  obtain ⟨h8,l155⟩ := l8.taken (j:=155) e run8
  have r8 : Recorded c (event c.base 8) m8 m155 := h8.recorded rfl
  refine ⟨m155,r2 (r3 (r4 (r5 (r6 (r7 (r8 (.done _))))))),⟨l155,?_,mem,?_⟩⟩
  all_goals simp (disch := decide) only [controls,m155,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a11,a13] <;> first | exact ctl | rfl

end Libp2p.ScoreMeshLeave.RISCV64
