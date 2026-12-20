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

theorem scalarYes (e : Boundary c p s) (h : At c p s t (c.base+232))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x ≠ 2#64) :
    ∃ u, Segment c.base c.caller t (scalarEvents c) u ∧ At c p s u (c.base+144) ∧
      (view p u) = (view p t) := by
  let m58 := t
  have l58 : Live c p s m58 58 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex58 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 58 m58) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m59 := advanceRegister c.base 58 m58 .x5 (2#64)
  obtain ⟨h58,l59⟩ := l58.writeReg (j:=59) e .x5 (2#64) rfl (by decide) rfl ex58
  have r58 : Recorded c (event c.base 58) m58 m59 := h58.recorded rfl
  have p59_15 : m59.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m59,m58,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p59_5 : m59.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m59,m58,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run59 := (stepBranch (j:=36) (k:=60) e l59 8100
    (.Regidx 15) (.Regidx 5) .BNE (x) (2#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p59_15)) (reg5 _ _ ((prepare_read (by decide)).trans p59_5))).1
  have test59 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (2#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test59] at run59
  let m36 := redirect c.base 59 36 m59
  obtain ⟨h59,l36⟩ := l59.taken (j:=36) e run59
  have r59 : Recorded c (event c.base 59) m59 m36 := h59.recorded rfl
  refine ⟨m36,(r58 (r59 (.done _))),⟨⟨l36.stable,h.frame,h.saved⟩,l36.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m36,m59,m58,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem scalarNo (e : Boundary c p s) (h : At c p s t (c.base+232))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x = 2#64) :
    ∃ u, Segment c.base c.caller t (scalarEvents c) u ∧ At c p s u (c.base+240) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m58 := t
  have l58 : Live c p s m58 58 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex58 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 58 m58) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m59 := advanceRegister c.base 58 m58 .x5 (2#64)
  obtain ⟨h58,l59⟩ := l58.writeReg (j:=59) e .x5 (2#64) rfl (by decide) rfl ex58
  have r58 : Recorded c (event c.base 58) m58 m59 := h58.recorded rfl
  have p59_15 : m59.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m59,m58,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p59_5 : m59.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m59,m58,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run59 := (stepBranch (j:=36) (k:=60) e l59 8100
    (.Regidx 15) (.Regidx 5) .BNE (x) (2#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p59_15)) (reg5 _ _ ((prepare_read (by decide)).trans p59_5))).1
  have test59 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (2#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test59] at run59
  let m60 := proceed c.base 59 m59
  obtain ⟨h59,l60⟩ := l59.fall (j:=60) e rfl run59
  have r59 : Recorded c (event c.base 59) m59 m60 := h59.recorded rfl
  refine ⟨m60,(r58 (r59 (.done _))),⟨⟨l60.stable,h.frame,h.saved⟩,l60.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m60,m59,m58,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


theorem isTopicYes (e : Boundary c p s) (h : At c p s t (c.base+256))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x = 1#64) :
    ∃ u, Segment c.base c.caller t (isTopicEvents c) u ∧ At c p s u (c.base+300) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m64 := t
  have l64 : Live c p s m64 64 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex64 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 64 m64) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
    rfl (put5 _ _)
  let m65 := advanceRegister c.base 64 m64 .x5 (1#64)
  obtain ⟨h64,l65⟩ := l64.writeReg (j:=65) e .x5 (1#64) rfl (by decide) rfl ex64
  have r64 : Recorded c (event c.base 64) m64 m65 := h64.recorded rfl
  have p65_15 : m65.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m65,m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p65_5 : m65.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m65,m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run65 := (stepBranch (j:=75) (k:=66) e l65 40
    (.Regidx 15) (.Regidx 5) .BEQ (x) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p65_15)) (reg5 _ _ ((prepare_read (by decide)).trans p65_5))).1
  have test65 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (1#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test65] at run65
  let m75 := redirect c.base 65 75 m65
  obtain ⟨h65,l75⟩ := l65.taken (j:=75) e run65
  have r65 : Recorded c (event c.base 65) m65 m75 := h65.recorded rfl
  refine ⟨m75,(r64 (r65 (.done _))),⟨⟨l75.stable,h.frame,h.saved⟩,l75.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m75,m65,m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem isTopicNo (e : Boundary c p s) (h : At c p s t (c.base+256))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x ≠ 1#64) :
    ∃ u, Segment c.base c.caller t (isTopicEvents c) u ∧ At c p s u (c.base+264) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m64 := t
  have l64 : Live c p s m64 64 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex64 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 64 m64) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
    rfl (put5 _ _)
  let m65 := advanceRegister c.base 64 m64 .x5 (1#64)
  obtain ⟨h64,l65⟩ := l64.writeReg (j:=65) e .x5 (1#64) rfl (by decide) rfl ex64
  have r64 : Recorded c (event c.base 64) m64 m65 := h64.recorded rfl
  have p65_15 : m65.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m65,m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p65_5 : m65.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m65,m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run65 := (stepBranch (j:=75) (k:=66) e l65 40
    (.Regidx 15) (.Regidx 5) .BEQ (x) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p65_15)) (reg5 _ _ ((prepare_read (by decide)).trans p65_5))).1
  have test65 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (1#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test65] at run65
  let m66 := proceed c.base 65 m65
  obtain ⟨h65,l66⟩ := l65.fall (j:=66) e rfl run65
  have r65 : Recorded c (event c.base 65) m65 m66 := h65.recorded rfl
  refine ⟨m66,(r64 (r65 (.done _))),⟨⟨l66.stable,h.frame,h.saved⟩,l66.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m66,m65,m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


theorem isGroupYes (e : Boundary c p s) (h : At c p s t (c.base+264))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x = 2#64) :
    ∃ u, Segment c.base c.caller t (isGroupEvents c) u ∧ At c p s u (c.base+312) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m66 := t
  have l66 : Live c p s m66 66 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex66 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 66 m66) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m67 := advanceRegister c.base 66 m66 .x5 (2#64)
  obtain ⟨h66,l67⟩ := l66.writeReg (j:=67) e .x5 (2#64) rfl (by decide) rfl ex66
  have r66 : Recorded c (event c.base 66) m66 m67 := h66.recorded rfl
  have p67_15 : m67.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m67,m66,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p67_5 : m67.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m67,m66,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run67 := (stepBranch (j:=78) (k:=68) e l67 44
    (.Regidx 15) (.Regidx 5) .BEQ (x) (2#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p67_15)) (reg5 _ _ ((prepare_read (by decide)).trans p67_5))).1
  have test67 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (2#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test67] at run67
  let m78 := redirect c.base 67 78 m67
  obtain ⟨h67,l78⟩ := l67.taken (j:=78) e run67
  have r67 : Recorded c (event c.base 67) m67 m78 := h67.recorded rfl
  refine ⟨m78,(r66 (r67 (.done _))),⟨⟨l78.stable,h.frame,h.saved⟩,l78.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m78,m67,m66,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem isGroupNo (e : Boundary c p s) (h : At c p s t (c.base+264))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x ≠ 2#64) :
    ∃ u, Segment c.base c.caller t (isGroupEvents c) u ∧ At c p s u (c.base+272) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m66 := t
  have l66 : Live c p s m66 66 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex66 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 66 m66) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m67 := advanceRegister c.base 66 m66 .x5 (2#64)
  obtain ⟨h66,l67⟩ := l66.writeReg (j:=67) e .x5 (2#64) rfl (by decide) rfl ex66
  have r66 : Recorded c (event c.base 66) m66 m67 := h66.recorded rfl
  have p67_15 : m67.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m67,m66,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p67_5 : m67.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m67,m66,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run67 := (stepBranch (j:=78) (k:=68) e l67 44
    (.Regidx 15) (.Regidx 5) .BEQ (x) (2#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p67_15)) (reg5 _ _ ((prepare_read (by decide)).trans p67_5))).1
  have test67 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (2#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test67] at run67
  let m68 := proceed c.base 67 m67
  obtain ⟨h67,l68⟩ := l67.fall (j:=68) e rfl run67
  have r67 : Recorded c (event c.base 67) m67 m68 := h67.recorded rfl
  refine ⟨m68,(r66 (r67 (.done _))),⟨⟨l68.stable,h.frame,h.saved⟩,l68.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m68,m67,m66,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


theorem isMessageYes (e : Boundary c p s) (h : At c p s t (c.base+272))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x = 3#64) :
    ∃ u, Segment c.base c.caller t (isMessageEvents c) u ∧ At c p s u (c.base+324) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m68 := t
  have l68 : Live c p s m68 68 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex68 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 68 m68) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 3
    rfl (put5 _ _)
  let m69 := advanceRegister c.base 68 m68 .x5 (3#64)
  obtain ⟨h68,l69⟩ := l68.writeReg (j:=69) e .x5 (3#64) rfl (by decide) rfl ex68
  have r68 : Recorded c (event c.base 68) m68 m69 := h68.recorded rfl
  have p69_15 : m69.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m69,m68,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p69_5 : m69.regs.get? .x5 = some (3#64) := by
    simp (disch := decide) only [m69,m68,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run69 := (stepBranch (j:=81) (k:=70) e l69 48
    (.Regidx 15) (.Regidx 5) .BEQ (x) (3#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p69_15)) (reg5 _ _ ((prepare_read (by decide)).trans p69_5))).1
  have test69 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (3#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test69] at run69
  let m81 := redirect c.base 69 81 m69
  obtain ⟨h69,l81⟩ := l69.taken (j:=81) e run69
  have r69 : Recorded c (event c.base 69) m69 m81 := h69.recorded rfl
  refine ⟨m81,(r68 (r69 (.done _))),⟨⟨l81.stable,h.frame,h.saved⟩,l81.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m81,m69,m68,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem isMessageNo (e : Boundary c p s) (h : At c p s t (c.base+272))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x ≠ 3#64) :
    ∃ u, Segment c.base c.caller t (isMessageEvents c) u ∧ At c p s u (c.base+280) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m68 := t
  have l68 : Live c p s m68 68 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex68 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 68 m68) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 3
    rfl (put5 _ _)
  let m69 := advanceRegister c.base 68 m68 .x5 (3#64)
  obtain ⟨h68,l69⟩ := l68.writeReg (j:=69) e .x5 (3#64) rfl (by decide) rfl ex68
  have r68 : Recorded c (event c.base 68) m68 m69 := h68.recorded rfl
  have p69_15 : m69.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m69,m68,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p69_5 : m69.regs.get? .x5 = some (3#64) := by
    simp (disch := decide) only [m69,m68,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run69 := (stepBranch (j:=81) (k:=70) e l69 48
    (.Regidx 15) (.Regidx 5) .BEQ (x) (3#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p69_15)) (reg5 _ _ ((prepare_read (by decide)).trans p69_5))).1
  have test69 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (3#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test69] at run69
  let m70 := proceed c.base 69 m69
  obtain ⟨h69,l70⟩ := l69.fall (j:=70) e rfl run69
  have r69 : Recorded c (event c.base 69) m69 m70 := h69.recorded rfl
  refine ⟨m70,(r68 (r69 (.done _))),⟨⟨l70.stable,h.frame,h.saved⟩,l70.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m70,m69,m68,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


end Libp2p.RpcPartial.RISCV64
