import Models.YamuxFrameRISCV64Events
import Proofs.YamuxFrameRISCV64Scratch
noncomputable section

namespace Libp2p.YamuxFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem badVersionYes (e : Boundary c p s) (h : At c p s t (c.base+48))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (badVersionEvents c) u ∧ At c p s u (c.base+980) ∧
      (view p u) = (view p t) := by
  let m12 := t
  have l12 : Live c p s m12 12 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p12_15 : m12.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m12,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run12 := (stepBranch (j:=245) (k:=13) e l12 932
    (.Regidx 15) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p12_15)) rfl).1
  have test12 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test12] at run12
  let m245 := redirect c.base 12 245 m12
  obtain ⟨h12,l245⟩ := l12.taken (j:=245) e run12
  have r12 : Recorded c (event c.base 12) m12 m245 := h12.recorded rfl
  refine ⟨m245,(r12 (.done _)),⟨⟨l245.stable,h.frame,h.saved⟩,l245.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m245,m12,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem badVersionNo (e : Boundary c p s) (h : At c p s t (c.base+48))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (badVersionEvents c) u ∧ At c p s u (c.base+52) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m12 := t
  have l12 : Live c p s m12 12 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p12_15 : m12.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m12,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run12 := (stepBranch (j:=245) (k:=13) e l12 932
    (.Regidx 15) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p12_15)) rfl).1
  have test12 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test12] at run12
  let m13 := proceed c.base 12 m12
  obtain ⟨h12,l13⟩ := l12.fall (j:=13) e rfl run12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  refine ⟨m13,(r12 (.done _)),⟨⟨l13.stable,h.frame,h.saved⟩,l13.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m13,m12,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


theorem isPingYes (e : Boundary c p s) (h : At c p s t (c.base+256))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 2#64) :
    ∃ u, Segment c.base c.caller t (isPingEvents c) u ∧ At c p s u (c.base+824) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 := by
  let m64 := t
  have l64 : Live c p s m64 64 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex64 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 64 m64) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m65 := advanceRegister c.base 64 m64 .x5 (2#64)
  obtain ⟨h64,l65⟩ := l64.writeReg (j:=65) e .x5 (2#64) rfl (by decide) rfl ex64
  have r64 : Recorded c (event c.base 64) m64 m65 := h64.recorded rfl
  have p65_16 : m65.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m65,m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p65_5 : m65.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m65,m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run65 := (stepBranch (j:=206) (k:=66) e l65 564
    (.Regidx 16) (.Regidx 5) .BEQ (x) (2#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p65_16)) (reg5 _ _ ((prepare_read (by decide)).trans p65_5))).1
  have test65 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (2#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test65] at run65
  let m206 := redirect c.base 65 206 m65
  obtain ⟨h65,l206⟩ := l65.taken (j:=206) e run65
  have r65 : Recorded c (event c.base 65) m65 m206 := h65.recorded rfl
  refine ⟨m206,(r64 (r65 (.done _))),⟨⟨l206.stable,h.frame,h.saved⟩,l206.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m206,m65,m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem isPingNo (e : Boundary c p s) (h : At c p s t (c.base+256))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 2#64) :
    ∃ u, Segment c.base c.caller t (isPingEvents c) u ∧ At c p s u (c.base+264) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m64 := t
  have l64 : Live c p s m64 64 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex64 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 64 m64) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m65 := advanceRegister c.base 64 m64 .x5 (2#64)
  obtain ⟨h64,l65⟩ := l64.writeReg (j:=65) e .x5 (2#64) rfl (by decide) rfl ex64
  have r64 : Recorded c (event c.base 64) m64 m65 := h64.recorded rfl
  have p65_16 : m65.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m65,m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p65_5 : m65.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m65,m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run65 := (stepBranch (j:=206) (k:=66) e l65 564
    (.Regidx 16) (.Regidx 5) .BEQ (x) (2#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p65_16)) (reg5 _ _ ((prepare_read (by decide)).trans p65_5))).1
  have test65 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (2#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test65] at run65
  let m66 := proceed c.base 65 m65
  obtain ⟨h65,l66⟩ := l65.fall (j:=66) e rfl run65
  have r65 : Recorded c (event c.base 65) m65 m66 := h65.recorded rfl
  refine ⟨m66,(r64 (r65 (.done _))),⟨⟨l66.stable,h.frame,h.saved⟩,l66.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m66,m65,m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem badTypeYes (e : Boundary c p s) (h : At c p s t (c.base+264))
    (in6 : t.regs.get? .x16 = some (x)) (ok : 2#64 ≤ x) :
    ∃ u, Segment c.base c.caller t (badTypeEvents c) u ∧ At c p s u (c.base+980) ∧
      (view p u) = (view p t) := by
  let m66 := t
  have l66 : Live c p s m66 66 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex66 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 66 m66) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m67 := advanceRegister c.base 66 m66 .x5 (2#64)
  obtain ⟨h66,l67⟩ := l66.writeReg (j:=67) e .x5 (2#64) rfl (by decide) rfl ex66
  have r66 : Recorded c (event c.base 66) m66 m67 := h66.recorded rfl
  have p67_16 : m67.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m67,m66,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p67_5 : m67.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m67,m66,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run67 := (stepBranch (j:=245) (k:=68) e l67 712
    (.Regidx 16) (.Regidx 5) .BGEU (x) (2#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p67_16)) (reg5 _ _ ((prepare_read (by decide)).trans p67_5))).1
  have test67 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (2#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test67] at run67
  let m245 := redirect c.base 67 245 m67
  obtain ⟨h67,l245⟩ := l67.taken (j:=245) e run67
  have r67 : Recorded c (event c.base 67) m67 m245 := h67.recorded rfl
  refine ⟨m245,(r66 (r67 (.done _))),⟨⟨l245.stable,h.frame,h.saved⟩,l245.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m245,m67,m66,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem badTypeNo (e : Boundary c p s) (h : At c p s t (c.base+264))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x < 2#64) :
    ∃ u, Segment c.base c.caller t (badTypeEvents c) u ∧ At c p s u (c.base+272) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 := by
  let m66 := t
  have l66 : Live c p s m66 66 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex66 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 66 m66) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m67 := advanceRegister c.base 66 m66 .x5 (2#64)
  obtain ⟨h66,l67⟩ := l66.writeReg (j:=67) e .x5 (2#64) rfl (by decide) rfl ex66
  have r66 : Recorded c (event c.base 66) m66 m67 := h66.recorded rfl
  have p67_16 : m67.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m67,m66,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p67_5 : m67.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m67,m66,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run67 := (stepBranch (j:=245) (k:=68) e l67 712
    (.Regidx 16) (.Regidx 5) .BGEU (x) (2#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p67_16)) (reg5 _ _ ((prepare_read (by decide)).trans p67_5))).1
  have test67 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (2#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test67] at run67
  let m68 := proceed c.base 67 m67
  obtain ⟨h67,l68⟩ := l67.fall (j:=68) e rfl run67
  have r67 : Recorded c (event c.base 67) m67 m68 := h67.recorded rfl
  refine ⟨m68,(r66 (r67 (.done _))),⟨⟨l68.stable,h.frame,h.saved⟩,l68.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m68,m67,m66,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem zeroIDYes (e : Boundary c p s) (h : At c p s t (c.base+276))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (zeroIDEvents c) u ∧ At c p s u (c.base+980) ∧
      (view p u) = (view p t) := by
  let m69 := t
  have l69 : Live c p s m69 69 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p69_15 : m69.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m69,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run69 := (stepBranch (j:=245) (k:=70) e l69 704
    (.Regidx 15) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p69_15)) rfl).1
  have test69 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test69] at run69
  let m245 := redirect c.base 69 245 m69
  obtain ⟨h69,l245⟩ := l69.taken (j:=245) e run69
  have r69 : Recorded c (event c.base 69) m69 m245 := h69.recorded rfl
  refine ⟨m245,(r69 (.done _)),⟨⟨l245.stable,h.frame,h.saved⟩,l245.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m245,m69,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem zeroIDNo (e : Boundary c p s) (h : At c p s t (c.base+276))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (zeroIDEvents c) u ∧ At c p s u (c.base+280) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 := by
  let m69 := t
  have l69 : Live c p s m69 69 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p69_15 : m69.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m69,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run69 := (stepBranch (j:=245) (k:=70) e l69 704
    (.Regidx 15) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p69_15)) rfl).1
  have test69 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test69] at run69
  let m70 := proceed c.base 69 m69
  obtain ⟨h69,l70⟩ := l69.fall (j:=70) e rfl run69
  have r69 : Recorded c (event c.base 69) m69 m70 := h69.recorded rfl
  refine ⟨m70,(r69 (.done _)),⟨⟨l70.stable,h.frame,h.saved⟩,l70.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m70,m69,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


end Libp2p.YamuxFrame.RISCV64
