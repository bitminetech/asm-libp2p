import Models.RpcMsgRISCV64Events
import Proofs.RpcMsgRISCV64Scratch
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem extensionYes (e : Boundary c p s) (h : At c p s t (c.base+276))
    (in5 : t.regs.get? .x15 = some (x)) (ok : 7#64 ≤ x) :
    ∃ u, Segment c.base c.caller t (extensionEvents c) u ∧ At c p s u (c.base+108) ∧
      (view p u) = (view p t) := by
  let m69 := t
  have l69 : Live c p s m69 69 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex69 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 69 m69) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 7
    rfl (put5 _ _)
  let m70 := advanceRegister c.base 69 m69 .x5 (7#64)
  obtain ⟨h69,l70⟩ := l69.writeReg (j:=70) e .x5 (7#64) rfl (by decide) rfl ex69
  have r69 : Recorded c (event c.base 69) m69 m70 := h69.recorded rfl
  have p70_15 : m70.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m70,m69,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p70_5 : m70.regs.get? .x5 = some (7#64) := by
    simp (disch := decide) only [m70,m69,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run70 := (stepBranch (j:=27) (k:=71) e l70 8020
    (.Regidx 15) (.Regidx 5) .BGEU (x) (7#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p70_15)) (reg5 _ _ ((prepare_read (by decide)).trans p70_5))).1
  have test70 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (7#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test70] at run70
  let m27 := redirect c.base 70 27 m70
  obtain ⟨h70,l27⟩ := l70.taken (j:=27) e run70
  have r70 : Recorded c (event c.base 70) m70 m27 := h70.recorded rfl
  refine ⟨m27,(r69 (r70 (.done _))),⟨⟨l27.stable,h.frame,h.saved⟩,l27.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m27,m70,m69,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem extensionNo (e : Boundary c p s) (h : At c p s t (c.base+276))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x < 7#64) :
    ∃ u, Segment c.base c.caller t (extensionEvents c) u ∧ At c p s u (c.base+284) ∧
      (view p u) = (view p t) := by
  let m69 := t
  have l69 : Live c p s m69 69 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex69 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 69 m69) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 7
    rfl (put5 _ _)
  let m70 := advanceRegister c.base 69 m69 .x5 (7#64)
  obtain ⟨h69,l70⟩ := l69.writeReg (j:=70) e .x5 (7#64) rfl (by decide) rfl ex69
  have r69 : Recorded c (event c.base 69) m69 m70 := h69.recorded rfl
  have p70_15 : m70.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m70,m69,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p70_5 : m70.regs.get? .x5 = some (7#64) := by
    simp (disch := decide) only [m70,m69,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run70 := (stepBranch (j:=27) (k:=71) e l70 8020
    (.Regidx 15) (.Regidx 5) .BGEU (x) (7#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p70_15)) (reg5 _ _ ((prepare_read (by decide)).trans p70_5))).1
  have test70 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (7#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test70] at run70
  let m71 := proceed c.base 70 m70
  obtain ⟨h70,l71⟩ := l70.fall (j:=71) e rfl run70
  have r70 : Recorded c (event c.base 70) m70 m71 := h70.recorded rfl
  refine ⟨m71,(r69 (r70 (.done _))),⟨⟨l71.stable,h.frame,h.saved⟩,l71.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m71,m70,m69,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


theorem signDoneYes (e : Boundary c p s) (h : At c p s t (c.base+292)) :
    ∃ u, Segment c.base c.caller t (signDoneEvents c) u ∧ At c p s u (c.base+108) ∧
      (view p u) = (view p t) := by
  let m73 := t
  have l73 : Live c p s m73 73 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m27 := redirect c.base 73 27 m73
  obtain ⟨h73,l27⟩ := stepJump (j:=27) e l73 2096968 rfl rfl
  have r73 : Recorded c (event c.base 73) m73 m27 := h73.recorded rfl
  refine ⟨m27,(r73 (.done _)),⟨⟨l27.stable,h.frame,h.saved⟩,l27.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m27,m73,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.RpcMsg.RISCV64
