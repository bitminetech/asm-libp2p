import Models.OnDisconnectRISCV64Events
import Proofs.OnDisconnectRISCV64Scratch
noncomputable section

namespace Libp2p.OnDisconnect.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem absentYes (e : Boundary c p s) (h : At c p s t (c.base+36))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (absentEvents c) u ∧ At c p s u (c.base+160) ∧
      (view p u) = (view p t) := by
  let m9 := t
  have l9 : Live c p s m9 9 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p9_14 : m9.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m9,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run9 := (stepBranch (j:=40) (k:=10) e l9 124
    (.Regidx 14) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p9_14)) rfl).1
  have test9 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test9] at run9
  let m40 := redirect c.base 9 40 m9
  obtain ⟨h9,l40⟩ := l9.taken (j:=40) e run9
  have r9 : Recorded c (event c.base 9) m9 m40 := h9.recorded rfl
  refine ⟨m40,(r9 (.done _)),⟨⟨l40.stable,h.frame,h.saved⟩,l40.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m40,m9,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]

theorem absentNo (e : Boundary c p s) (h : At c p s t (c.base+36))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (absentEvents c) u ∧ At c p s u (c.base+40) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m9 := t
  have l9 : Live c p s m9 9 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p9_14 : m9.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m9,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run9 := (stepBranch (j:=40) (k:=10) e l9 124
    (.Regidx 14) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p9_14)) rfl).1
  have test9 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test9] at run9
  let m10 := proceed c.base 9 m9
  obtain ⟨h9,l10⟩ := l9.fall (j:=10) e rfl run9
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  refine ⟨m10,(r9 (.done _)),⟨⟨l10.stable,h.frame,h.saved⟩,l10.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m10,m9,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem chooseYes (e : Boundary c p s) (h : At c p s t (c.base+120))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (chooseEvents c) u ∧ At c p s u (c.base+128) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m30 := t
  have l30 : Live c p s m30 30 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p30_14 : m30.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m30,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run30 := (stepBranch (j:=32) (k:=31) e l30 8
    (.Regidx 14) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p30_14)) rfl).1
  have test30 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test30] at run30
  let m32 := redirect c.base 30 32 m30
  obtain ⟨h30,l32⟩ := l30.taken (j:=32) e run30
  have r30 : Recorded c (event c.base 30) m30 m32 := h30.recorded rfl
  refine ⟨m32,(r30 (.done _)),⟨⟨l32.stable,h.frame,h.saved⟩,l32.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m32,m30,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]

theorem chooseNo (e : Boundary c p s) (h : At c p s t (c.base+120))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (chooseEvents c) u ∧ At c p s u (c.base+124) ∧
      (view p u) = (view p t) := by
  let m30 := t
  have l30 : Live c p s m30 30 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p30_14 : m30.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m30,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run30 := (stepBranch (j:=32) (k:=31) e l30 8
    (.Regidx 14) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p30_14)) rfl).1
  have test30 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test30] at run30
  let m31 := proceed c.base 30 m30
  obtain ⟨h30,l31⟩ := l30.fall (j:=31) e rfl run30
  have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
  refine ⟨m31,(r30 (.done _)),⟨⟨l31.stable,h.frame,h.saved⟩,l31.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m31,m30,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem repeatCloseYes (e : Boundary c p s) (h : At c p s t (c.base+156))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (repeatCloseEvents c) u ∧ At c p s u (c.base+100) ∧
      (view p u) = (view p t) := by
  let m39 := t
  have l39 : Live c p s m39 39 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p39_14 : m39.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m39,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run39 := (stepBranch (j:=25) (k:=40) e l39 8136
    (.Regidx 14) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p39_14)) rfl).1
  have test39 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test39] at run39
  let m25 := redirect c.base 39 25 m39
  obtain ⟨h39,l25⟩ := l39.taken (j:=25) e run39
  have r39 : Recorded c (event c.base 39) m39 m25 := h39.recorded rfl
  refine ⟨m25,(r39 (.done _)),⟨⟨l25.stable,h.frame,h.saved⟩,l25.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m25,m39,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]

theorem repeatCloseNo (e : Boundary c p s) (h : At c p s t (c.base+156))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (repeatCloseEvents c) u ∧ At c p s u (c.base+160) ∧
      (view p u) = (view p t) := by
  let m39 := t
  have l39 : Live c p s m39 39 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p39_14 : m39.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m39,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run39 := (stepBranch (j:=25) (k:=40) e l39 8136
    (.Regidx 14) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p39_14)) rfl).1
  have test39 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test39] at run39
  let m40 := proceed c.base 39 m39
  obtain ⟨h39,l40⟩ := l39.fall (j:=40) e rfl run39
  have r39 : Recorded c (event c.base 39) m39 m40 := h39.recorded rfl
  refine ⟨m40,(r39 (.done _)),⟨⟨l40.stable,h.frame,h.saved⟩,l40.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m40,m39,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


end Libp2p.OnDisconnect.RISCV64
