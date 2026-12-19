import Models.QDialFailedRISCV64Events
import Proofs.QDialFailedRISCV64Scratch
noncomputable section

namespace Libp2p.QDialFailed.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem missYes (e : Boundary c p s) (h : At c p s t (c.base+36))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (missEvents c) u ∧ At c p s u (c.base+124) ∧
      (view p u) = (view p t) := by
  let m9 := t
  have l9 : Live c p s m9 9 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p9_14 : m9.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m9,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run9 := (stepBranch (j:=31) (k:=10) e l9 88
    (.Regidx 14) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p9_14)) rfl).1
  have test9 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test9] at run9
  let m31 := redirect c.base 9 31 m9
  obtain ⟨h9,l31⟩ := l9.taken (j:=31) e run9
  have r9 : Recorded c (event c.base 9) m9 m31 := h9.recorded rfl
  refine ⟨m31,(r9 (.done _)),⟨⟨l31.stable,h.frame,h.saved⟩,l31.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m31,m9,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]

theorem missNo (e : Boundary c p s) (h : At c p s t (c.base+36))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (missEvents c) u ∧ At c p s u (c.base+40) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m9 := t
  have l9 : Live c p s m9 9 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p9_14 : m9.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m9,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run9 := (stepBranch (j:=31) (k:=10) e l9 88
    (.Regidx 14) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p9_14)) rfl).1
  have test9 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test9] at run9
  let m10 := proceed c.base 9 m9
  obtain ⟨h9,l10⟩ := l9.fall (j:=10) e rfl run9
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  refine ⟨m10,(r9 (.done _)),⟨⟨l10.stable,h.frame,h.saved⟩,l10.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m10,m9,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem transportYes (e : Boundary c p s) (h : At c p s t (c.base+56))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (transportEvents c) u ∧ At c p s u (c.base+124) ∧
      (view p u) = (view p t) := by
  let m14 := t
  have l14 : Live c p s m14 14 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p14_16 : m14.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m14,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run14 := (stepBranch (j:=31) (k:=15) e l14 68
    (.Regidx 16) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p14_16)) rfl).1
  have test14 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test14] at run14
  let m31 := redirect c.base 14 31 m14
  obtain ⟨h14,l31⟩ := l14.taken (j:=31) e run14
  have r14 : Recorded c (event c.base 14) m14 m31 := h14.recorded rfl
  refine ⟨m31,(r14 (.done _)),⟨⟨l31.stable,h.frame,h.saved⟩,l31.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m31,m14,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem transportNo (e : Boundary c p s) (h : At c p s t (c.base+56))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (transportEvents c) u ∧ At c p s u (c.base+60) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m14 := t
  have l14 : Live c p s m14 14 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p14_16 : m14.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m14,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run14 := (stepBranch (j:=31) (k:=15) e l14 68
    (.Regidx 16) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p14_16)) rfl).1
  have test14 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test14] at run14
  let m15 := proceed c.base 14 m14
  obtain ⟨h14,l15⟩ := l14.fall (j:=15) e rfl run14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  refine ⟨m15,(r14 (.done _)),⟨⟨l15.stable,h.frame,h.saved⟩,l15.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m15,m14,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem inactiveYes (e : Boundary c p s) (h : At c p s t (c.base+68))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x ≠ 1#64) :
    ∃ u, Segment c.base c.caller t (inactiveEvents c) u ∧ At c p s u (c.base+124) ∧
      (view p u) = (view p t) := by
  let m17 := t
  have l17 : Live c p s m17 17 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex17 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 17 m17) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
    rfl (put5 _ _)
  let m18 := advanceRegister c.base 17 m17 .x5 (1#64)
  obtain ⟨h17,l18⟩ := l17.writeReg (j:=18) e .x5 (1#64) rfl (by decide) rfl ex17
  have r17 : Recorded c (event c.base 17) m17 m18 := h17.recorded rfl
  have p18_15 : m18.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m18,m17,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p18_5 : m18.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m18,m17,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run18 := (stepBranch (j:=31) (k:=19) e l18 52
    (.Regidx 15) (.Regidx 5) .BNE (x) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p18_15)) (reg5 _ _ ((prepare_read (by decide)).trans p18_5))).1
  have test18 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (1#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test18] at run18
  let m31 := redirect c.base 18 31 m18
  obtain ⟨h18,l31⟩ := l18.taken (j:=31) e run18
  have r18 : Recorded c (event c.base 18) m18 m31 := h18.recorded rfl
  refine ⟨m31,(r17 (r18 (.done _))),⟨⟨l31.stable,h.frame,h.saved⟩,l31.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m31,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem inactiveNo (e : Boundary c p s) (h : At c p s t (c.base+68))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x = 1#64) :
    ∃ u, Segment c.base c.caller t (inactiveEvents c) u ∧ At c p s u (c.base+76) ∧
      (view p u) = (view p t) := by
  let m17 := t
  have l17 : Live c p s m17 17 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex17 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 17 m17) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
    rfl (put5 _ _)
  let m18 := advanceRegister c.base 17 m17 .x5 (1#64)
  obtain ⟨h17,l18⟩ := l17.writeReg (j:=18) e .x5 (1#64) rfl (by decide) rfl ex17
  have r17 : Recorded c (event c.base 17) m17 m18 := h17.recorded rfl
  have p18_15 : m18.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m18,m17,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p18_5 : m18.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m18,m17,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run18 := (stepBranch (j:=31) (k:=19) e l18 52
    (.Regidx 15) (.Regidx 5) .BNE (x) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p18_15)) (reg5 _ _ ((prepare_read (by decide)).trans p18_5))).1
  have test18 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (1#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test18] at run18
  let m19 := proceed c.base 18 m18
  obtain ⟨h18,l19⟩ := l18.fall (j:=19) e rfl run18
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  refine ⟨m19,(r17 (r18 (.done _))),⟨⟨l19.stable,h.frame,h.saved⟩,l19.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m19,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


end Libp2p.QDialFailed.RISCV64
