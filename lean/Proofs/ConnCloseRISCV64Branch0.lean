import Models.ConnCloseRISCV64Events
import Proofs.ConnCloseRISCV64Scratch
noncomputable section

namespace Libp2p.ConnClose.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem skipPhaseYes (e : Boundary c p s) (h : At c p s t (c.base+44))
    (in5 : t.regs.get? .x15 = some (x)) (ok : 6#64 ≤ x) :
    ∃ u, Segment c.base c.caller t (skipPhaseEvents c) u ∧ At c p s u (c.base+140) ∧
      (view p u) = (view p t) := by
  let m11 := t
  have l11 : Live c p s m11 11 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex11 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 11 m11) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 6
    rfl (put5 _ _)
  let m12 := advanceRegister c.base 11 m11 .x5 (6#64)
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=12) e .x5 (6#64) rfl (by decide) rfl ex11
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  have p12_15 : m12.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m12,m11,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p12_5 : m12.regs.get? .x5 = some (6#64) := by
    simp (disch := decide) only [m12,m11,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run12 := (stepBranch (j:=35) (k:=13) e l12 92
    (.Regidx 15) (.Regidx 5) .BGEU (x) (6#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p12_15)) (reg5 _ _ ((prepare_read (by decide)).trans p12_5))).1
  have test12 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (6#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test12] at run12
  let m35 := redirect c.base 12 35 m12
  obtain ⟨h12,l35⟩ := l12.taken (j:=35) e run12
  have r12 : Recorded c (event c.base 12) m12 m35 := h12.recorded rfl
  refine ⟨m35,(r11 (r12 (.done _))),⟨⟨l35.stable,h.frame,h.saved⟩,l35.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m35,m12,m11,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem skipPhaseNo (e : Boundary c p s) (h : At c p s t (c.base+44))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x < 6#64) :
    ∃ u, Segment c.base c.caller t (skipPhaseEvents c) u ∧ At c p s u (c.base+52) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x11 = t.regs.get? .x11 ∧
      u.regs.get? .x12 = t.regs.get? .x12 ∧
      u.regs.get? .x13 = t.regs.get? .x13 := by
  let m11 := t
  have l11 : Live c p s m11 11 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex11 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 11 m11) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 6
    rfl (put5 _ _)
  let m12 := advanceRegister c.base 11 m11 .x5 (6#64)
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=12) e .x5 (6#64) rfl (by decide) rfl ex11
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  have p12_15 : m12.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m12,m11,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p12_5 : m12.regs.get? .x5 = some (6#64) := by
    simp (disch := decide) only [m12,m11,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run12 := (stepBranch (j:=35) (k:=13) e l12 92
    (.Regidx 15) (.Regidx 5) .BGEU (x) (6#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p12_15)) (reg5 _ _ ((prepare_read (by decide)).trans p12_5))).1
  have test12 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (6#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test12] at run12
  let m13 := proceed c.base 12 m12
  obtain ⟨h12,l13⟩ := l12.fall (j:=13) e rfl run12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  refine ⟨m13,(r11 (r12 (.done _))),⟨⟨l13.stable,h.frame,h.saved⟩,l13.pc,?_⟩,rfl,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m13,m12,m11,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


end Libp2p.ConnClose.RISCV64
