import Models.ConnTeardownRISCV64Events
import Proofs.ConnTeardownRISCV64Scratch
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
theorem skipKindYes (e : Boundary c p s) (h : At c p s t (c.base+276))
    (in6 : t.regs.get? .x16 = some (x)) (ok : 2#64 ≤ x) :
    ∃ u, Segment c.base c.caller t (skipKindEvents c) u ∧ At c p s u (c.base+344) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 := by
  let m69 := t
  have l69 : Live c p s m69 69 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex69 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 69 m69) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m70 := advanceRegister c.base 69 m69 .x5 (2#64)
  obtain ⟨h69,l70⟩ := l69.writeReg (j:=70) e .x5 (2#64) rfl (by decide) rfl ex69
  have r69 : Recorded c (event c.base 69) m69 m70 := h69.recorded rfl
  have p70_16 : m70.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m70,m69,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p70_5 : m70.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m70,m69,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run70 := (stepBranch (j:=86) (k:=71) e l70 64
    (.Regidx 16) (.Regidx 5) .BGEU (x) (2#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p70_16)) (reg5 _ _ ((prepare_read (by decide)).trans p70_5))).1
  have test70 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (2#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test70] at run70
  let m86 := redirect c.base 70 86 m70
  obtain ⟨h70,l86⟩ := l70.taken (j:=86) e run70
  have r70 : Recorded c (event c.base 70) m70 m86 := h70.recorded rfl
  refine ⟨m86,(r69 (r70 (.done _))),⟨⟨l86.stable,h.frame,h.saved⟩,l86.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m86,m70,m69,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem skipKindNo (e : Boundary c p s) (h : At c p s t (c.base+276))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x < 2#64) :
    ∃ u, Segment c.base c.caller t (skipKindEvents c) u ∧ At c p s u (c.base+284) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x13 = t.regs.get? .x13 := by
  let m69 := t
  have l69 : Live c p s m69 69 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex69 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 69 m69) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m70 := advanceRegister c.base 69 m69 .x5 (2#64)
  obtain ⟨h69,l70⟩ := l69.writeReg (j:=70) e .x5 (2#64) rfl (by decide) rfl ex69
  have r69 : Recorded c (event c.base 69) m69 m70 := h69.recorded rfl
  have p70_16 : m70.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m70,m69,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p70_5 : m70.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m70,m69,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run70 := (stepBranch (j:=86) (k:=71) e l70 64
    (.Regidx 16) (.Regidx 5) .BGEU (x) (2#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p70_16)) (reg5 _ _ ((prepare_read (by decide)).trans p70_5))).1
  have test70 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (2#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test70] at run70
  let m71 := proceed c.base 70 m70
  obtain ⟨h70,l71⟩ := l70.fall (j:=71) e rfl run70
  have r70 : Recorded c (event c.base 70) m70 m71 := h70.recorded rfl
  refine ⟨m71,(r69 (r70 (.done _))),⟨⟨l71.stable,h.frame,h.saved⟩,l71.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m71,m70,m69,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem missingYes (e : Boundary c p s) (h : At c p s t (c.base+288))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (missingEvents c) u ∧ At c p s u (c.base+344) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 := by
  let m72 := t
  have l72 : Live c p s m72 72 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex72 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 72 m72) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m73 := advanceRegister c.base 72 m72 .x5 (18446744073709551615#64)
  obtain ⟨h72,l73⟩ := l72.writeReg (j:=73) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex72
  have r72 : Recorded c (event c.base 72) m72 m73 := h72.recorded rfl
  have p73_16 : m73.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m73,m72,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p73_5 : m73.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m73,m72,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run73 := (stepBranch (j:=86) (k:=74) e l73 52
    (.Regidx 16) (.Regidx 5) .BEQ (x) (18446744073709551615#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p73_16)) (reg5 _ _ ((prepare_read (by decide)).trans p73_5))).1
  have test73 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (18446744073709551615#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test73] at run73
  let m86 := redirect c.base 73 86 m73
  obtain ⟨h73,l86⟩ := l73.taken (j:=86) e run73
  have r73 : Recorded c (event c.base 73) m73 m86 := h73.recorded rfl
  refine ⟨m86,(r72 (r73 (.done _))),⟨⟨l86.stable,h.frame,h.saved⟩,l86.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m86,m73,m72,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem missingNo (e : Boundary c p s) (h : At c p s t (c.base+288))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (missingEvents c) u ∧ At c p s u (c.base+296) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m72 := t
  have l72 : Live c p s m72 72 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex72 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 72 m72) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m73 := advanceRegister c.base 72 m72 .x5 (18446744073709551615#64)
  obtain ⟨h72,l73⟩ := l72.writeReg (j:=73) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex72
  have r72 : Recorded c (event c.base 72) m72 m73 := h72.recorded rfl
  have p73_16 : m73.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m73,m72,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p73_5 : m73.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m73,m72,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run73 := (stepBranch (j:=86) (k:=74) e l73 52
    (.Regidx 16) (.Regidx 5) .BEQ (x) (18446744073709551615#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p73_16)) (reg5 _ _ ((prepare_read (by decide)).trans p73_5))).1
  have test73 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (18446744073709551615#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test73] at run73
  let m74 := proceed c.base 73 m73
  obtain ⟨h73,l74⟩ := l73.fall (j:=74) e rfl run73
  have r73 : Recorded c (event c.base 73) m73 m74 := h73.recorded rfl
  refine ⟨m74,(r72 (r73 (.done _))),⟨⟨l74.stable,h.frame,h.saved⟩,l74.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m74,m73,m72,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem againYes (e : Boundary c p s) (h : At c p s t (c.base+356)) :
    ∃ u, Segment c.base c.caller t (againEvents c) u ∧ At c p s u (c.base+40) ∧
      (view p u) = (view p t) := by
  let m89 := t
  have l89 : Live c p s m89 89 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m10 := redirect c.base 89 10 m89
  obtain ⟨h89,l10⟩ := stepJump (j:=10) e l89 2096836 rfl rfl
  have r89 : Recorded c (event c.base 89) m89 m10 := h89.recorded rfl
  refine ⟨m10,(r89 (.done _)),⟨⟨l10.stable,h.frame,h.saved⟩,l10.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m10,m89,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.ConnTeardown.RISCV64
