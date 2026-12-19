import Models.QClosedRISCV64Events
import Proofs.QClosedRISCV64Scratch
noncomputable section

namespace Libp2p.QClosed.RISCV64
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
    ∃ u, Segment c.base c.caller t (missEvents c) u ∧ At c p s u (c.base+96) ∧
      (view p u) = (view p t) := by
  let m8 := t
  have l8 : Live c p s m8 8 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p8_14 : m8.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m8,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run8 := (stepBranch (j:=24) (k:=9) e l8 64
    (.Regidx 14) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p8_14)) rfl).1
  have test8 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test8] at run8
  let m24 := redirect c.base 8 24 m8
  obtain ⟨h8,l24⟩ := l8.taken (j:=24) e run8
  have r8 : Recorded c (event c.base 8) m8 m24 := h8.recorded rfl
  refine ⟨m24,(r8 (.done _)),⟨⟨l24.stable,h.frame,h.saved⟩,l24.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m24,m8,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]

theorem missNo (e : Boundary c p s) (h : At c p s t (c.base+32))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (missEvents c) u ∧ At c p s u (c.base+36) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m8 := t
  have l8 : Live c p s m8 8 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p8_14 : m8.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m8,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run8 := (stepBranch (j:=24) (k:=9) e l8 64
    (.Regidx 14) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p8_14)) rfl).1
  have test8 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test8] at run8
  let m9 := proceed c.base 8 m8
  obtain ⟨h8,l9⟩ := l8.fall (j:=9) e rfl run8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  refine ⟨m9,(r8 (.done _)),⟨⟨l9.stable,h.frame,h.saved⟩,l9.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m9,m8,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem closingYes (e : Boundary c p s) (h : At c p s t (c.base+52))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x = 7#64) :
    ∃ u, Segment c.base c.caller t (closingEvents c) u ∧ At c p s u (c.base+84) ∧
      (view p u) = (view p t) := by
  let m13 := t
  have l13 : Live c p s m13 13 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex13 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 13 m13) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 7
    rfl (put5 _ _)
  let m14 := advanceRegister c.base 13 m13 .x5 (7#64)
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x5 (7#64) rfl (by decide) rfl ex13
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  have p14_15 : m14.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p14_5 : m14.regs.get? .x5 = some (7#64) := by
    simp (disch := decide) only [m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run14 := (stepBranch (j:=21) (k:=15) e l14 28
    (.Regidx 15) (.Regidx 5) .BEQ (x) (7#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p14_15)) (reg5 _ _ ((prepare_read (by decide)).trans p14_5))).1
  have test14 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (7#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test14] at run14
  let m21 := redirect c.base 14 21 m14
  obtain ⟨h14,l21⟩ := l14.taken (j:=21) e run14
  have r14 : Recorded c (event c.base 14) m14 m21 := h14.recorded rfl
  refine ⟨m21,(r13 (r14 (.done _))),⟨⟨l21.stable,h.frame,h.saved⟩,l21.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m21,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem closingNo (e : Boundary c p s) (h : At c p s t (c.base+52))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x ≠ 7#64) :
    ∃ u, Segment c.base c.caller t (closingEvents c) u ∧ At c p s u (c.base+60) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 := by
  let m13 := t
  have l13 : Live c p s m13 13 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex13 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 13 m13) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 7
    rfl (put5 _ _)
  let m14 := advanceRegister c.base 13 m13 .x5 (7#64)
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x5 (7#64) rfl (by decide) rfl ex13
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  have p14_15 : m14.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p14_5 : m14.regs.get? .x5 = some (7#64) := by
    simp (disch := decide) only [m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run14 := (stepBranch (j:=21) (k:=15) e l14 28
    (.Regidx 15) (.Regidx 5) .BEQ (x) (7#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p14_15)) (reg5 _ _ ((prepare_read (by decide)).trans p14_5))).1
  have test14 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (7#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test14] at run14
  let m15 := proceed c.base 14 m14
  obtain ⟨h14,l15⟩ := l14.fall (j:=15) e rfl run14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  refine ⟨m15,(r13 (r14 (.done _))),⟨⟨l15.stable,h.frame,h.saved⟩,l15.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


end Libp2p.QClosed.RISCV64
