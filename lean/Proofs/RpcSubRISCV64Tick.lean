import Models.RpcSubRISCV64Events
import Proofs.RpcSubRISCV64Scratch
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem stageInc (e : Boundary c p s)
    (h : At c p s t (c.base+356))
    (in4 : t.regs.get? .x14 = some (x))
    (in5 : t.regs.get? .x15 = some (y))
    (in6 : t.regs.get? .x16 = some (v)) :
    ∃ u, Segment c.base c.caller t (stageIncEvents c) u ∧ At c p s u (c.base+368) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some ((x + 1)) ∧
      u.regs.get? .x15 = some ((y + 1)) ∧
      u.regs.get? .x16 = some ((v - 1)) := by
  let m89 := t
  have l89 : Live c p s m89 89 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p89_14 : m89.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m89,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex89 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 89 m89) _ (.Regidx 14) (.Regidx 14) .ADDI (x) 1
    (reg14 _ _ ((prepare_read (by decide)).trans p89_14)) (put14 _ _)
  let m90 := advanceRegister c.base 89 m89 .x14 ((x + 1))
  obtain ⟨h89,l90⟩ := l89.writeReg (j:=90) e .x14 ((x + 1)) rfl (by decide) rfl ex89
  have r89 : Recorded c (event c.base 89) m89 m90 := h89.recorded rfl
  have p90_15 : m90.regs.get? .x15 = some (y) := by
    simp (disch := decide) only [m90,m89,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex90 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 90 m90) _ (.Regidx 15) (.Regidx 15) .ADDI (y) 1
    (reg15 _ _ ((prepare_read (by decide)).trans p90_15)) (put15 _ _)
  let m91 := advanceRegister c.base 90 m90 .x15 ((y + 1))
  obtain ⟨h90,l91⟩ := l90.writeReg (j:=91) e .x15 ((y + 1)) rfl (by decide) rfl ex90
  have r90 : Recorded c (event c.base 90) m90 m91 := h90.recorded rfl
  have p91_16 : m91.regs.get? .x16 = some (v) := by
    simp (disch := decide) only [m91,m90,m89,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex91 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 91 m91) _ (.Regidx 16) (.Regidx 16) .ADDI (v) 4095
    (reg16 _ _ ((prepare_read (by decide)).trans p91_16)) (put16 _ _)
  have subOne (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4095 = a - 1 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [subOne] at ex91
  let m92 := advanceRegister c.base 91 m91 .x16 ((v - 1))
  obtain ⟨h91,l92⟩ := l91.writeReg (j:=92) e .x16 ((v - 1)) rfl (by decide) rfl ex91
  have r91 : Recorded c (event c.base 91) m91 m92 := h91.recorded rfl
  have fr90 : Same c p s m90 := Same.advance h.frame c.base 89 .x14 ((x + 1))
  have fr91 : Same c p s m91 := Same.advance fr90 c.base 90 .x15 ((y + 1))
  have fr92 : Same c p s m92 := Same.advance fr91 c.base 91 .x16 ((v - 1))
  have mem : view p m92 = (view p t) := by
    simp only [m92,m91,m90,m89,kept_view,store_view e]
  have saved : Slots c s (view p m92) := by
    simp only [mem]
    exact h.saved
  refine ⟨m92,(r89 (r90 (r91 (.done _)))),⟨⟨l92.stable,fr92,saved⟩,l92.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m92,m91,m90,m89,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]


theorem publishInc (e : Boundary c p s)
    (h : At c p s t (c.base+696))
    (in4 : t.regs.get? .x14 = some (x))
    (in5 : t.regs.get? .x15 = some (y))
    (in6 : t.regs.get? .x16 = some (v)) :
    ∃ u, Segment c.base c.caller t (publishIncEvents c) u ∧ At c p s u (c.base+708) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some ((x + 1)) ∧
      u.regs.get? .x15 = some ((y + 1)) ∧
      u.regs.get? .x16 = some ((v - 1)) := by
  let m174 := t
  have l174 : Live c p s m174 174 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p174_14 : m174.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m174,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex174 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 174 m174) _ (.Regidx 14) (.Regidx 14) .ADDI (x) 1
    (reg14 _ _ ((prepare_read (by decide)).trans p174_14)) (put14 _ _)
  let m175 := advanceRegister c.base 174 m174 .x14 ((x + 1))
  obtain ⟨h174,l175⟩ := l174.writeReg (j:=175) e .x14 ((x + 1)) rfl (by decide) rfl ex174
  have r174 : Recorded c (event c.base 174) m174 m175 := h174.recorded rfl
  have p175_15 : m175.regs.get? .x15 = some (y) := by
    simp (disch := decide) only [m175,m174,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex175 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 175 m175) _ (.Regidx 15) (.Regidx 15) .ADDI (y) 1
    (reg15 _ _ ((prepare_read (by decide)).trans p175_15)) (put15 _ _)
  let m176 := advanceRegister c.base 175 m175 .x15 ((y + 1))
  obtain ⟨h175,l176⟩ := l175.writeReg (j:=176) e .x15 ((y + 1)) rfl (by decide) rfl ex175
  have r175 : Recorded c (event c.base 175) m175 m176 := h175.recorded rfl
  have p176_16 : m176.regs.get? .x16 = some (v) := by
    simp (disch := decide) only [m176,m175,m174,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex176 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 176 m176) _ (.Regidx 16) (.Regidx 16) .ADDI (v) 4095
    (reg16 _ _ ((prepare_read (by decide)).trans p176_16)) (put16 _ _)
  have subOne (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4095 = a - 1 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [subOne] at ex176
  let m177 := advanceRegister c.base 176 m176 .x16 ((v - 1))
  obtain ⟨h176,l177⟩ := l176.writeReg (j:=177) e .x16 ((v - 1)) rfl (by decide) rfl ex176
  have r176 : Recorded c (event c.base 176) m176 m177 := h176.recorded rfl
  have fr175 : Same c p s m175 := Same.advance h.frame c.base 174 .x14 ((x + 1))
  have fr176 : Same c p s m176 := Same.advance fr175 c.base 175 .x15 ((y + 1))
  have fr177 : Same c p s m177 := Same.advance fr176 c.base 176 .x16 ((v - 1))
  have mem : view p m177 = (view p t) := by
    simp only [m177,m176,m175,m174,kept_view,store_view e]
  have saved : Slots c s (view p m177) := by
    simp only [mem]
    exact h.saved
  refine ⟨m177,(r174 (r175 (r176 (.done _)))),⟨⟨l177.stable,fr177,saved⟩,l177.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m177,m176,m175,m174,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]


end Libp2p.RpcSub.RISCV64
