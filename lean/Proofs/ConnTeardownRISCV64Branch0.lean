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
theorem emptyYes (e : Boundary c p s) (h : At c p s t (c.base+56))
    (in3 : t.regs.get? .x13 = some (x)) (ok : x = 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (emptyEvents c) u ∧ At c p s u (c.base+360) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m14 := t
  have l14 : Live c p s m14 14 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex14 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 14 m14) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m15 := advanceRegister c.base 14 m14 .x5 (18446744073709551615#64)
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  have p15_13 : m15.regs.get? .x13 = some (x) := by
    simp (disch := decide) only [m15,m14,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3,show (7:Word) = 7#64 from rfl]
  have p15_5 : m15.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m15,m14,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3,show (7:Word) = 7#64 from rfl]
  have run15 := (stepBranch (j:=90) (k:=16) e l15 300
    (.Regidx 13) (.Regidx 5) .BEQ (x) (18446744073709551615#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p15_13)) (reg5 _ _ ((prepare_read (by decide)).trans p15_5))).1
  have test15 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (18446744073709551615#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test15] at run15
  let m90 := redirect c.base 15 90 m15
  obtain ⟨h15,l90⟩ := l15.taken (j:=90) e run15
  have r15 : Recorded c (event c.base 15) m15 m90 := h15.recorded rfl
  refine ⟨m90,(r14 (r15 (.done _))),⟨⟨l90.stable,h.frame,h.saved⟩,l90.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m90,m15,m14,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3]

theorem emptyNo (e : Boundary c p s) (h : At c p s t (c.base+56))
    (in3 : t.regs.get? .x13 = some (x)) (ok : x ≠ 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (emptyEvents c) u ∧ At c p s u (c.base+64) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x13 = t.regs.get? .x13 ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m14 := t
  have l14 : Live c p s m14 14 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex14 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 14 m14) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m15 := advanceRegister c.base 14 m14 .x5 (18446744073709551615#64)
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  have p15_13 : m15.regs.get? .x13 = some (x) := by
    simp (disch := decide) only [m15,m14,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3,show (7:Word) = 7#64 from rfl]
  have p15_5 : m15.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m15,m14,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3,show (7:Word) = 7#64 from rfl]
  have run15 := (stepBranch (j:=90) (k:=16) e l15 300
    (.Regidx 13) (.Regidx 5) .BEQ (x) (18446744073709551615#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p15_13)) (reg5 _ _ ((prepare_read (by decide)).trans p15_5))).1
  have test15 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (18446744073709551615#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test15] at run15
  let m16 := proceed c.base 15 m15
  obtain ⟨h15,l16⟩ := l15.fall (j:=16) e rfl run15
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  refine ⟨m16,(r14 (r15 (.done _))),⟨⟨l16.stable,h.frame,h.saved⟩,l16.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m16,m15,m14,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3]

theorem lastLinkYes (e : Boundary c p s) (h : At c p s t (c.base+232))
    (in7 : t.regs.get? .x17 = some (x)) (ok : x = 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (lastLinkEvents c) u ∧ At c p s u (c.base+260) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x13 = t.regs.get? .x13 := by
  let m58 := t
  have l58 : Live c p s m58 58 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex58 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 58 m58) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m59 := advanceRegister c.base 58 m58 .x5 (18446744073709551615#64)
  obtain ⟨h58,l59⟩ := l58.writeReg (j:=59) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex58
  have r58 : Recorded c (event c.base 58) m58 m59 := h58.recorded rfl
  have p59_17 : m59.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m59,m58,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have p59_5 : m59.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m59,m58,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have run59 := (stepBranch (j:=65) (k:=60) e l59 24
    (.Regidx 17) (.Regidx 5) .BEQ (x) (18446744073709551615#64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p59_17)) (reg5 _ _ ((prepare_read (by decide)).trans p59_5))).1
  have test59 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (18446744073709551615#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test59] at run59
  let m65 := redirect c.base 59 65 m59
  obtain ⟨h59,l65⟩ := l59.taken (j:=65) e run59
  have r59 : Recorded c (event c.base 59) m59 m65 := h59.recorded rfl
  refine ⟨m65,(r58 (r59 (.done _))),⟨⟨l65.stable,h.frame,h.saved⟩,l65.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m65,m59,m58,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]

theorem lastLinkNo (e : Boundary c p s) (h : At c p s t (c.base+232))
    (in7 : t.regs.get? .x17 = some (x)) (ok : x ≠ 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (lastLinkEvents c) u ∧ At c p s u (c.base+240) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x13 = t.regs.get? .x13 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m58 := t
  have l58 : Live c p s m58 58 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex58 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 58 m58) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m59 := advanceRegister c.base 58 m58 .x5 (18446744073709551615#64)
  obtain ⟨h58,l59⟩ := l58.writeReg (j:=59) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex58
  have r58 : Recorded c (event c.base 58) m58 m59 := h58.recorded rfl
  have p59_17 : m59.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m59,m58,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have p59_5 : m59.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m59,m58,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have run59 := (stepBranch (j:=65) (k:=60) e l59 24
    (.Regidx 17) (.Regidx 5) .BEQ (x) (18446744073709551615#64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p59_17)) (reg5 _ _ ((prepare_read (by decide)).trans p59_5))).1
  have test59 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (18446744073709551615#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test59] at run59
  let m60 := proceed c.base 59 m59
  obtain ⟨h59,l60⟩ := l59.fall (j:=60) e rfl run59
  have r59 : Recorded c (event c.base 59) m59 m60 := h59.recorded rfl
  refine ⟨m60,(r58 (r59 (.done _))),⟨⟨l60.stable,h.frame,h.saved⟩,l60.pc,?_⟩,rfl,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m60,m59,m58,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]


end Libp2p.ConnTeardown.RISCV64
