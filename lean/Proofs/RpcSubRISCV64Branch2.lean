import Models.RpcSubRISCV64Events
import Proofs.RpcSubRISCV64Scratch
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem noOptionYes (e : Boundary c p s) (h : At c p s t (c.base+264))
    (in7 : t.regs.get? .x17 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (noOptionEvents c) u ∧ At c p s u (c.base+104) ∧
      (view p u) = (view p t) := by
  let m66 := t
  have l66 : Live c p s m66 66 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p66_17 : m66.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m66,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have run66 := (stepBranch (j:=26) (k:=67) e l66 8032
    (.Regidx 17) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p66_17)) rfl).1
  have test66 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test66] at run66
  let m26 := redirect c.base 66 26 m66
  obtain ⟨h66,l26⟩ := l66.taken (j:=26) e run66
  have r66 : Recorded c (event c.base 66) m66 m26 := h66.recorded rfl
  refine ⟨m26,(r66 (.done _)),⟨⟨l26.stable,h.frame,h.saved⟩,l26.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m26,m66,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]

theorem noOptionNo (e : Boundary c p s) (h : At c p s t (c.base+264))
    (in7 : t.regs.get? .x17 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (noOptionEvents c) u ∧ At c p s u (c.base+268) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x15 = t.regs.get? .x15 := by
  let m66 := t
  have l66 : Live c p s m66 66 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p66_17 : m66.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m66,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have run66 := (stepBranch (j:=26) (k:=67) e l66 8032
    (.Regidx 17) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p66_17)) rfl).1
  have test66 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test66] at run66
  let m67 := proceed c.base 66 m66
  obtain ⟨h66,l67⟩ := l66.fall (j:=67) e rfl run66
  have r66 : Recorded c (event c.base 66) m66 m67 := h66.recorded rfl
  refine ⟨m67,(r66 (.done _)),⟨⟨l67.stable,h.frame,h.saved⟩,l67.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m67,m66,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]


theorem notRequestYes (e : Boundary c p s) (h : At c p s t (c.base+268))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x ≠ 3#64) :
    ∃ u, Segment c.base c.caller t (notRequestEvents c) u ∧ At c p s u (c.base+288) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x15 = t.regs.get? .x15 := by
  let m67 := t
  have l67 : Live c p s m67 67 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex67 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 67 m67) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 3
    rfl (put5 _ _)
  let m68 := advanceRegister c.base 67 m67 .x5 (3#64)
  obtain ⟨h67,l68⟩ := l67.writeReg (j:=68) e .x5 (3#64) rfl (by decide) rfl ex67
  have r67 : Recorded c (event c.base 67) m67 m68 := h67.recorded rfl
  have p68_15 : m68.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m68,m67,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p68_5 : m68.regs.get? .x5 = some (3#64) := by
    simp (disch := decide) only [m68,m67,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run68 := (stepBranch (j:=72) (k:=69) e l68 16
    (.Regidx 15) (.Regidx 5) .BNE (x) (3#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p68_15)) (reg5 _ _ ((prepare_read (by decide)).trans p68_5))).1
  have test68 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (3#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test68] at run68
  let m72 := redirect c.base 68 72 m68
  obtain ⟨h68,l72⟩ := l68.taken (j:=72) e run68
  have r68 : Recorded c (event c.base 68) m68 m72 := h68.recorded rfl
  refine ⟨m72,(r67 (r68 (.done _))),⟨⟨l72.stable,h.frame,h.saved⟩,l72.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m72,m68,m67,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem notRequestNo (e : Boundary c p s) (h : At c p s t (c.base+268))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x = 3#64) :
    ∃ u, Segment c.base c.caller t (notRequestEvents c) u ∧ At c p s u (c.base+276) ∧
      (view p u) = (view p t) := by
  let m67 := t
  have l67 : Live c p s m67 67 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex67 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 67 m67) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 3
    rfl (put5 _ _)
  let m68 := advanceRegister c.base 67 m67 .x5 (3#64)
  obtain ⟨h67,l68⟩ := l67.writeReg (j:=68) e .x5 (3#64) rfl (by decide) rfl ex67
  have r67 : Recorded c (event c.base 67) m67 m68 := h67.recorded rfl
  have p68_15 : m68.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m68,m67,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p68_5 : m68.regs.get? .x5 = some (3#64) := by
    simp (disch := decide) only [m68,m67,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run68 := (stepBranch (j:=72) (k:=69) e l68 16
    (.Regidx 15) (.Regidx 5) .BNE (x) (3#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p68_15)) (reg5 _ _ ((prepare_read (by decide)).trans p68_5))).1
  have test68 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (3#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test68] at run68
  let m69 := proceed c.base 68 m68
  obtain ⟨h68,l69⟩ := l68.fall (j:=69) e rfl run68
  have r68 : Recorded c (event c.base 68) m68 m69 := h68.recorded rfl
  refine ⟨m69,(r67 (r68 (.done _))),⟨⟨l69.stable,h.frame,h.saved⟩,l69.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m69,m68,m67,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


theorem requestDoneYes (e : Boundary c p s) (h : At c p s t (c.base+284)) :
    ∃ u, Segment c.base c.caller t (requestDoneEvents c) u ∧ At c p s u (c.base+104) ∧
      (view p u) = (view p t) := by
  let m71 := t
  have l71 : Live c p s m71 71 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m26 := redirect c.base 71 26 m71
  obtain ⟨h71,l26⟩ := stepJump (j:=26) e l71 2096972 rfl rfl
  have r71 : Recorded c (event c.base 71) m71 m26 := h71.recorded rfl
  refine ⟨m26,(r71 (.done _)),⟨⟨l26.stable,h.frame,h.saved⟩,l26.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m26,m71,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem otherYes (e : Boundary c p s) (h : At c p s t (c.base+288))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x ≠ 4#64) :
    ∃ u, Segment c.base c.caller t (otherEvents c) u ∧ At c p s u (c.base+104) ∧
      (view p u) = (view p t) := by
  let m72 := t
  have l72 : Live c p s m72 72 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex72 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 72 m72) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4
    rfl (put5 _ _)
  let m73 := advanceRegister c.base 72 m72 .x5 (4#64)
  obtain ⟨h72,l73⟩ := l72.writeReg (j:=73) e .x5 (4#64) rfl (by decide) rfl ex72
  have r72 : Recorded c (event c.base 72) m72 m73 := h72.recorded rfl
  have p73_15 : m73.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m73,m72,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p73_5 : m73.regs.get? .x5 = some (4#64) := by
    simp (disch := decide) only [m73,m72,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run73 := (stepBranch (j:=26) (k:=74) e l73 8004
    (.Regidx 15) (.Regidx 5) .BNE (x) (4#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p73_15)) (reg5 _ _ ((prepare_read (by decide)).trans p73_5))).1
  have test73 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (4#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test73] at run73
  let m26 := redirect c.base 73 26 m73
  obtain ⟨h73,l26⟩ := l73.taken (j:=26) e run73
  have r73 : Recorded c (event c.base 73) m73 m26 := h73.recorded rfl
  refine ⟨m26,(r72 (r73 (.done _))),⟨⟨l26.stable,h.frame,h.saved⟩,l26.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m26,m73,m72,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem otherNo (e : Boundary c p s) (h : At c p s t (c.base+288))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x = 4#64) :
    ∃ u, Segment c.base c.caller t (otherEvents c) u ∧ At c p s u (c.base+296) ∧
      (view p u) = (view p t) := by
  let m72 := t
  have l72 : Live c p s m72 72 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex72 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 72 m72) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4
    rfl (put5 _ _)
  let m73 := advanceRegister c.base 72 m72 .x5 (4#64)
  obtain ⟨h72,l73⟩ := l72.writeReg (j:=73) e .x5 (4#64) rfl (by decide) rfl ex72
  have r72 : Recorded c (event c.base 72) m72 m73 := h72.recorded rfl
  have p73_15 : m73.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m73,m72,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p73_5 : m73.regs.get? .x5 = some (4#64) := by
    simp (disch := decide) only [m73,m72,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run73 := (stepBranch (j:=26) (k:=74) e l73 8004
    (.Regidx 15) (.Regidx 5) .BNE (x) (4#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p73_15)) (reg5 _ _ ((prepare_read (by decide)).trans p73_5))).1
  have test73 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (4#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test73] at run73
  let m74 := proceed c.base 73 m73
  obtain ⟨h73,l74⟩ := l73.fall (j:=74) e rfl run73
  have r73 : Recorded c (event c.base 73) m73 m74 := h73.recorded rfl
  refine ⟨m74,(r72 (r73 (.done _))),⟨⟨l74.stable,h.frame,h.saved⟩,l74.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m74,m73,m72,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


theorem supportDoneYes (e : Boundary c p s) (h : At c p s t (c.base+308)) :
    ∃ u, Segment c.base c.caller t (supportDoneEvents c) u ∧ At c p s u (c.base+104) ∧
      (view p u) = (view p t) := by
  let m77 := t
  have l77 : Live c p s m77 77 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m26 := redirect c.base 77 26 m77
  obtain ⟨h77,l26⟩ := stepJump (j:=26) e l77 2096948 rfl rfl
  have r77 : Recorded c (event c.base 77) m77 m26 := h77.recorded rfl
  refine ⟨m26,(r77 (.done _)),⟨⟨l26.stable,h.frame,h.saved⟩,l26.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m26,m77,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.RpcSub.RISCV64
