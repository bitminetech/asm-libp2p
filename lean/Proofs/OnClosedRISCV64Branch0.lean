import Models.OnClosedRISCV64Events
import Proofs.OnClosedRISCV64Scratch
noncomputable section

namespace Libp2p.OnClosed.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem missYes (e : Boundary c p s) (h : At c p s t (c.base+32))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (missEvents c) u ∧ At c p s u (c.base+108) ∧
      (view p u) = (view p t) := by
  let m8 := t
  have l8 : Live c p s m8 8 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p8_14 : m8.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m8,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run8 := (stepBranch (j:=27) (k:=9) e l8 76
    (.Regidx 14) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p8_14)) rfl).1
  have test8 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test8] at run8
  let m27 := redirect c.base 8 27 m8
  obtain ⟨h8,l27⟩ := l8.taken (j:=27) e run8
  have r8 : Recorded c (event c.base 8) m8 m27 := h8.recorded rfl
  refine ⟨m27,(r8 (.done _)),⟨⟨l27.stable,h.frame,h.saved⟩,l27.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m27,m8,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]

theorem missNo (e : Boundary c p s) (h : At c p s t (c.base+32))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (missEvents c) u ∧ At c p s u (c.base+36) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m8 := t
  have l8 : Live c p s m8 8 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p8_14 : m8.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m8,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run8 := (stepBranch (j:=27) (k:=9) e l8 76
    (.Regidx 14) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p8_14)) rfl).1
  have test8 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test8] at run8
  let m9 := proceed c.base 8 m8
  obtain ⟨h8,l9⟩ := l8.fall (j:=9) e rfl run8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  refine ⟨m9,(r8 (.done _)),⟨⟨l9.stable,h.frame,h.saved⟩,l9.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m9,m8,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem transportYes (e : Boundary c p s) (h : At c p s t (c.base+52))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (transportEvents c) u ∧ At c p s u (c.base+108) ∧
      (view p u) = (view p t) := by
  let m13 := t
  have l13 : Live c p s m13 13 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p13_16 : m13.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run13 := (stepBranch (j:=27) (k:=14) e l13 56
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p13_16)) rfl).1
  have test13 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test13] at run13
  let m27 := redirect c.base 13 27 m13
  obtain ⟨h13,l27⟩ := l13.taken (j:=27) e run13
  have r13 : Recorded c (event c.base 13) m13 m27 := h13.recorded rfl
  refine ⟨m27,(r13 (.done _)),⟨⟨l27.stable,h.frame,h.saved⟩,l27.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m27,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem transportNo (e : Boundary c p s) (h : At c p s t (c.base+52))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (transportEvents c) u ∧ At c p s u (c.base+56) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m13 := t
  have l13 : Live c p s m13 13 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p13_16 : m13.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run13 := (stepBranch (j:=27) (k:=14) e l13 56
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p13_16)) rfl).1
  have test13 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test13] at run13
  let m14 := proceed c.base 13 m13
  obtain ⟨h13,l14⟩ := l13.fall (j:=14) e rfl run13
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  refine ⟨m14,(r13 (.done _)),⟨⟨l14.stable,h.frame,h.saved⟩,l14.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem closingYes (e : Boundary c p s) (h : At c p s t (c.base+64))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x = 7#64) :
    ∃ u, Segment c.base c.caller t (closingEvents c) u ∧ At c p s u (c.base+96) ∧
      (view p u) = (view p t) := by
  let m16 := t
  have l16 : Live c p s m16 16 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex16 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 16 m16) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 7
    rfl (put5 _ _)
  let m17 := advanceRegister c.base 16 m16 .x5 (7#64)
  obtain ⟨h16,l17⟩ := l16.writeReg (j:=17) e .x5 (7#64) rfl (by decide) rfl ex16
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  have p17_15 : m17.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m17,m16,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p17_5 : m17.regs.get? .x5 = some (7#64) := by
    simp (disch := decide) only [m17,m16,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run17 := (stepBranch (j:=24) (k:=18) e l17 28
    (.Regidx 15) (.Regidx 5) .BEQ (x) (7#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p17_15)) (reg5 _ _ ((prepare_read (by decide)).trans p17_5))).1
  have test17 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (7#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test17] at run17
  let m24 := redirect c.base 17 24 m17
  obtain ⟨h17,l24⟩ := l17.taken (j:=24) e run17
  have r17 : Recorded c (event c.base 17) m17 m24 := h17.recorded rfl
  refine ⟨m24,(r16 (r17 (.done _))),⟨⟨l24.stable,h.frame,h.saved⟩,l24.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m24,m17,m16,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem closingNo (e : Boundary c p s) (h : At c p s t (c.base+64))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x ≠ 7#64) :
    ∃ u, Segment c.base c.caller t (closingEvents c) u ∧ At c p s u (c.base+72) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 := by
  let m16 := t
  have l16 : Live c p s m16 16 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex16 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 16 m16) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 7
    rfl (put5 _ _)
  let m17 := advanceRegister c.base 16 m16 .x5 (7#64)
  obtain ⟨h16,l17⟩ := l16.writeReg (j:=17) e .x5 (7#64) rfl (by decide) rfl ex16
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  have p17_15 : m17.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m17,m16,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p17_5 : m17.regs.get? .x5 = some (7#64) := by
    simp (disch := decide) only [m17,m16,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run17 := (stepBranch (j:=24) (k:=18) e l17 28
    (.Regidx 15) (.Regidx 5) .BEQ (x) (7#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p17_15)) (reg5 _ _ ((prepare_read (by decide)).trans p17_5))).1
  have test17 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (7#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test17] at run17
  let m18 := proceed c.base 17 m17
  obtain ⟨h17,l18⟩ := l17.fall (j:=18) e rfl run17
  have r17 : Recorded c (event c.base 17) m17 m18 := h17.recorded rfl
  refine ⟨m18,(r16 (r17 (.done _))),⟨⟨l18.stable,h.frame,h.saved⟩,l18.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m18,m17,m16,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


end Libp2p.OnClosed.RISCV64
