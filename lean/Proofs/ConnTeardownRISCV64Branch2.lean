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
theorem unboundYes (e : Boundary c p s) (h : At c p s t (c.base+364))
    (in3 : t.regs.get? .x13 = some (x)) (ok : x = 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (unboundEvents c) u ∧ At c p s u (c.base+656) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m91 := t
  have l91 : Live c p s m91 91 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex91 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 91 m91) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m92 := advanceRegister c.base 91 m91 .x5 (18446744073709551615#64)
  obtain ⟨h91,l92⟩ := l91.writeReg (j:=92) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex91
  have r91 : Recorded c (event c.base 91) m91 m92 := h91.recorded rfl
  have p92_13 : m92.regs.get? .x13 = some (x) := by
    simp (disch := decide) only [m92,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3,show (7:Word) = 7#64 from rfl]
  have p92_5 : m92.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m92,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3,show (7:Word) = 7#64 from rfl]
  have run92 := (stepBranch (j:=164) (k:=93) e l92 288
    (.Regidx 13) (.Regidx 5) .BEQ (x) (18446744073709551615#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p92_13)) (reg5 _ _ ((prepare_read (by decide)).trans p92_5))).1
  have test92 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (18446744073709551615#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test92] at run92
  let m164 := redirect c.base 92 164 m92
  obtain ⟨h92,l164⟩ := l92.taken (j:=164) e run92
  have r92 : Recorded c (event c.base 92) m92 m164 := h92.recorded rfl
  refine ⟨m164,(r91 (r92 (.done _))),⟨⟨l164.stable,h.frame,h.saved⟩,l164.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m164,m92,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3]

theorem unboundNo (e : Boundary c p s) (h : At c p s t (c.base+364))
    (in3 : t.regs.get? .x13 = some (x)) (ok : x ≠ 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (unboundEvents c) u ∧ At c p s u (c.base+372) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x13 = t.regs.get? .x13 ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m91 := t
  have l91 : Live c p s m91 91 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex91 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 91 m91) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m92 := advanceRegister c.base 91 m91 .x5 (18446744073709551615#64)
  obtain ⟨h91,l92⟩ := l91.writeReg (j:=92) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex91
  have r91 : Recorded c (event c.base 91) m91 m92 := h91.recorded rfl
  have p92_13 : m92.regs.get? .x13 = some (x) := by
    simp (disch := decide) only [m92,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3,show (7:Word) = 7#64 from rfl]
  have p92_5 : m92.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m92,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3,show (7:Word) = 7#64 from rfl]
  have run92 := (stepBranch (j:=164) (k:=93) e l92 288
    (.Regidx 13) (.Regidx 5) .BEQ (x) (18446744073709551615#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p92_13)) (reg5 _ _ ((prepare_read (by decide)).trans p92_5))).1
  have test92 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (18446744073709551615#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test92] at run92
  let m93 := proceed c.base 92 m92
  obtain ⟨h92,l93⟩ := l92.fall (j:=93) e rfl run92
  have r92 : Recorded c (event c.base 92) m92 m93 := h92.recorded rfl
  refine ⟨m93,(r91 (r92 (.done _))),⟨⟨l93.stable,h.frame,h.saved⟩,l93.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m93,m92,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3]

theorem secondaryYes (e : Boundary c p s) (h : At c p s t (c.base+436))
    (in5 : t.regs.get? .x15 = some (x))
    (in6 : t.regs.get? .x16 = some (y)) (ok : x ≠ y) :
    ∃ u, Segment c.base c.caller t (secondaryEvents c) u ∧ At c p s u (c.base+776) ∧
      (view p u) = (view p t) := by
  let m109 := t
  have l109 : Live c p s m109 109 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p109_15 : m109.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m109,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,in6,show (7:Word) = 7#64 from rfl]
  have p109_16 : m109.regs.get? .x16 = some (y) := by
    simp (disch := decide) only [m109,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,in6,show (7:Word) = 7#64 from rfl]
  have run109 := (stepBranch (j:=194) (k:=110) e l109 340
    (.Regidx 15) (.Regidx 16) .BNE (x) (y) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p109_15)) (reg16 _ _ ((prepare_read (by decide)).trans p109_16))).1
  have test109 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (y) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test109] at run109
  let m194 := redirect c.base 109 194 m109
  obtain ⟨h109,l194⟩ := l109.taken (j:=194) e run109
  have r109 : Recorded c (event c.base 109) m109 m194 := h109.recorded rfl
  refine ⟨m194,(r109 (.done _)),⟨⟨l194.stable,h.frame,h.saved⟩,l194.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m194,m109,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,in6]

theorem secondaryNo (e : Boundary c p s) (h : At c p s t (c.base+436))
    (in5 : t.regs.get? .x15 = some (x))
    (in6 : t.regs.get? .x16 = some (y)) (ok : x = y) :
    ∃ u, Segment c.base c.caller t (secondaryEvents c) u ∧ At c p s u (c.base+440) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 := by
  let m109 := t
  have l109 : Live c p s m109 109 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p109_15 : m109.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m109,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,in6,show (7:Word) = 7#64 from rfl]
  have p109_16 : m109.regs.get? .x16 = some (y) := by
    simp (disch := decide) only [m109,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,in6,show (7:Word) = 7#64 from rfl]
  have run109 := (stepBranch (j:=194) (k:=110) e l109 340
    (.Regidx 15) (.Regidx 16) .BNE (x) (y) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p109_15)) (reg16 _ _ ((prepare_read (by decide)).trans p109_16))).1
  have test109 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (y) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test109] at run109
  let m110 := proceed c.base 109 m109
  obtain ⟨h109,l110⟩ := l109.fall (j:=110) e rfl run109
  have r109 : Recorded c (event c.base 109) m109 m110 := h109.recorded rfl
  refine ⟨m110,(r109 (.done _)),⟨⟨l110.stable,h.frame,h.saved⟩,l110.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m110,m109,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,in6]

theorem noOtherYes (e : Boundary c p s) (h : At c p s t (c.base+456))
    (in3 : t.regs.get? .x13 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (noOtherEvents c) u ∧ At c p s u (c.base+576) ∧
      (view p u) = (view p t) := by
  let m114 := t
  have l114 : Live c p s m114 114 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p114_13 : m114.regs.get? .x13 = some (x) := by
    simp (disch := decide) only [m114,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3,show (7:Word) = 7#64 from rfl]
  have run114 := (stepBranch (j:=144) (k:=115) e l114 120
    (.Regidx 13) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p114_13)) rfl).1
  have test114 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test114] at run114
  let m144 := redirect c.base 114 144 m114
  obtain ⟨h114,l144⟩ := l114.taken (j:=144) e run114
  have r114 : Recorded c (event c.base 114) m114 m144 := h114.recorded rfl
  refine ⟨m144,(r114 (.done _)),⟨⟨l144.stable,h.frame,h.saved⟩,l144.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m144,m114,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3]

theorem noOtherNo (e : Boundary c p s) (h : At c p s t (c.base+456))
    (in3 : t.regs.get? .x13 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (noOtherEvents c) u ∧ At c p s u (c.base+460) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x13 = t.regs.get? .x13 := by
  let m114 := t
  have l114 : Live c p s m114 114 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p114_13 : m114.regs.get? .x13 = some (x) := by
    simp (disch := decide) only [m114,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3,show (7:Word) = 7#64 from rfl]
  have run114 := (stepBranch (j:=144) (k:=115) e l114 120
    (.Regidx 13) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p114_13)) rfl).1
  have test114 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test114] at run114
  let m115 := proceed c.base 114 m114
  obtain ⟨h114,l115⟩ := l114.fall (j:=115) e rfl run114
  have r114 : Recorded c (event c.base 114) m114 m115 := h114.recorded rfl
  refine ⟨m115,(r114 (.done _)),⟨⟨l115.stable,h.frame,h.saved⟩,l115.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m115,m114,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3]


end Libp2p.ConnTeardown.RISCV64
