import Models.RpcPartialRISCV64Events
import Proofs.RpcPartialRISCV64Scratch
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem unknownYes (e : Boundary c p s) (h : At c p s t (c.base+280))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x ≠ 4#64) :
    ∃ u, Segment c.base c.caller t (unknownEvents c) u ∧ At c p s u (c.base+144) ∧
      (view p u) = (view p t) := by
  let m70 := t
  have l70 : Live c p s m70 70 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex70 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 70 m70) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4
    rfl (put5 _ _)
  let m71 := advanceRegister c.base 70 m70 .x5 (4#64)
  obtain ⟨h70,l71⟩ := l70.writeReg (j:=71) e .x5 (4#64) rfl (by decide) rfl ex70
  have r70 : Recorded c (event c.base 70) m70 m71 := h70.recorded rfl
  have p71_15 : m71.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m71,m70,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p71_5 : m71.regs.get? .x5 = some (4#64) := by
    simp (disch := decide) only [m71,m70,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run71 := (stepBranch (j:=36) (k:=72) e l71 8052
    (.Regidx 15) (.Regidx 5) .BNE (x) (4#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p71_15)) (reg5 _ _ ((prepare_read (by decide)).trans p71_5))).1
  have test71 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (4#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test71] at run71
  let m36 := redirect c.base 71 36 m71
  obtain ⟨h71,l36⟩ := l71.taken (j:=36) e run71
  have r71 : Recorded c (event c.base 71) m71 m36 := h71.recorded rfl
  refine ⟨m36,(r70 (r71 (.done _))),⟨⟨l36.stable,h.frame,h.saved⟩,l36.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m36,m71,m70,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem unknownNo (e : Boundary c p s) (h : At c p s t (c.base+280))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x = 4#64) :
    ∃ u, Segment c.base c.caller t (unknownEvents c) u ∧ At c p s u (c.base+288) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m70 := t
  have l70 : Live c p s m70 70 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex70 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 70 m70) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4
    rfl (put5 _ _)
  let m71 := advanceRegister c.base 70 m70 .x5 (4#64)
  obtain ⟨h70,l71⟩ := l70.writeReg (j:=71) e .x5 (4#64) rfl (by decide) rfl ex70
  have r70 : Recorded c (event c.base 70) m70 m71 := h70.recorded rfl
  have p71_15 : m71.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m71,m70,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p71_5 : m71.regs.get? .x5 = some (4#64) := by
    simp (disch := decide) only [m71,m70,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run71 := (stepBranch (j:=36) (k:=72) e l71 8052
    (.Regidx 15) (.Regidx 5) .BNE (x) (4#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p71_15)) (reg5 _ _ ((prepare_read (by decide)).trans p71_5))).1
  have test71 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (4#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test71] at run71
  let m72 := proceed c.base 71 m71
  obtain ⟨h71,l72⟩ := l71.fall (j:=72) e rfl run71
  have r71 : Recorded c (event c.base 71) m71 m72 := h71.recorded rfl
  refine ⟨m72,(r70 (r71 (.done _))),⟨⟨l72.stable,h.frame,h.saved⟩,l72.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m72,m71,m70,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


theorem metadataDoneYes (e : Boundary c p s) (h : At c p s t (c.base+296)) :
    ∃ u, Segment c.base c.caller t (metadataDoneEvents c) u ∧ At c p s u (c.base+144) ∧
      (view p u) = (view p t) := by
  let m74 := t
  have l74 : Live c p s m74 74 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m36 := redirect c.base 74 36 m74
  obtain ⟨h74,l36⟩ := stepJump (j:=36) e l74 2097000 rfl rfl
  have r74 : Recorded c (event c.base 74) m74 m36 := h74.recorded rfl
  refine ⟨m36,(r74 (.done _)),⟨⟨l36.stable,h.frame,h.saved⟩,l36.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m36,m74,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem topicDoneYes (e : Boundary c p s) (h : At c p s t (c.base+308)) :
    ∃ u, Segment c.base c.caller t (topicDoneEvents c) u ∧ At c p s u (c.base+144) ∧
      (view p u) = (view p t) := by
  let m77 := t
  have l77 : Live c p s m77 77 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m36 := redirect c.base 77 36 m77
  obtain ⟨h77,l36⟩ := stepJump (j:=36) e l77 2096988 rfl rfl
  have r77 : Recorded c (event c.base 77) m77 m36 := h77.recorded rfl
  refine ⟨m36,(r77 (.done _)),⟨⟨l36.stable,h.frame,h.saved⟩,l36.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m36,m77,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem groupDoneYes (e : Boundary c p s) (h : At c p s t (c.base+320)) :
    ∃ u, Segment c.base c.caller t (groupDoneEvents c) u ∧ At c p s u (c.base+144) ∧
      (view p u) = (view p t) := by
  let m80 := t
  have l80 : Live c p s m80 80 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m36 := redirect c.base 80 36 m80
  obtain ⟨h80,l36⟩ := stepJump (j:=36) e l80 2096976 rfl rfl
  have r80 : Recorded c (event c.base 80) m80 m36 := h80.recorded rfl
  refine ⟨m36,(r80 (.done _)),⟨⟨l36.stable,h.frame,h.saved⟩,l36.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m36,m80,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem messageDoneYes (e : Boundary c p s) (h : At c p s t (c.base+332)) :
    ∃ u, Segment c.base c.caller t (messageDoneEvents c) u ∧ At c p s u (c.base+144) ∧
      (view p u) = (view p t) := by
  let m83 := t
  have l83 : Live c p s m83 83 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m36 := redirect c.base 83 36 m83
  obtain ⟨h83,l36⟩ := stepJump (j:=36) e l83 2096964 rfl rfl
  have r83 : Recorded c (event c.base 83) m83 m36 := h83.recorded rfl
  refine ⟨m36,(r83 (.done _)),⟨⟨l36.stable,h.frame,h.saved⟩,l36.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m36,m83,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.RpcPartial.RISCV64
