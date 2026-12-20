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

theorem stageInc (e : Boundary c p s)
    (h : At c p s t (c.base+388))
    (in4 : t.regs.get? .x14 = some (x))
    (in5 : t.regs.get? .x15 = some (y))
    (in6 : t.regs.get? .x16 = some (v)) :
    ∃ u, Segment c.base c.caller t (stageIncEvents c) u ∧ At c p s u (c.base+400) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some ((x + 1)) ∧
      u.regs.get? .x15 = some ((y + 1)) ∧
      u.regs.get? .x16 = some ((v - 1)) := by
  let m97 := t
  have l97 : Live c p s m97 97 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p97_14 : m97.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m97,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex97 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 97 m97) _ (.Regidx 14) (.Regidx 14) .ADDI (x) 1
    (reg14 _ _ ((prepare_read (by decide)).trans p97_14)) (put14 _ _)
  let m98 := advanceRegister c.base 97 m97 .x14 ((x + 1))
  obtain ⟨h97,l98⟩ := l97.writeReg (j:=98) e .x14 ((x + 1)) rfl (by decide) rfl ex97
  have r97 : Recorded c (event c.base 97) m97 m98 := h97.recorded rfl
  have p98_15 : m98.regs.get? .x15 = some (y) := by
    simp (disch := decide) only [m98,m97,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex98 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 98 m98) _ (.Regidx 15) (.Regidx 15) .ADDI (y) 1
    (reg15 _ _ ((prepare_read (by decide)).trans p98_15)) (put15 _ _)
  let m99 := advanceRegister c.base 98 m98 .x15 ((y + 1))
  obtain ⟨h98,l99⟩ := l98.writeReg (j:=99) e .x15 ((y + 1)) rfl (by decide) rfl ex98
  have r98 : Recorded c (event c.base 98) m98 m99 := h98.recorded rfl
  have p99_16 : m99.regs.get? .x16 = some (v) := by
    simp (disch := decide) only [m99,m98,m97,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex99 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 99 m99) _ (.Regidx 16) (.Regidx 16) .ADDI (v) 4095
    (reg16 _ _ ((prepare_read (by decide)).trans p99_16)) (put16 _ _)
  have subOne (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4095 = a - 1 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [subOne] at ex99
  let m100 := advanceRegister c.base 99 m99 .x16 ((v - 1))
  obtain ⟨h99,l100⟩ := l99.writeReg (j:=100) e .x16 ((v - 1)) rfl (by decide) rfl ex99
  have r99 : Recorded c (event c.base 99) m99 m100 := h99.recorded rfl
  have fr98 : Same c p s m98 := Same.advance h.frame c.base 97 .x14 ((x + 1))
  have fr99 : Same c p s m99 := Same.advance fr98 c.base 98 .x15 ((y + 1))
  have fr100 : Same c p s m100 := Same.advance fr99 c.base 99 .x16 ((v - 1))
  have mem : view p m100 = (view p t) := by
    simp only [m100,m99,m98,m97,kept_view,store_view e]
  have saved : Slots c s (view p m100) := by
    simp only [mem]
    exact h.saved
  refine ⟨m100,(r97 (r98 (r99 (.done _)))),⟨⟨l100.stable,fr100,saved⟩,l100.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m100,m99,m98,m97,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]


theorem publishInc (e : Boundary c p s)
    (h : At c p s t (c.base+728))
    (in4 : t.regs.get? .x14 = some (x))
    (in5 : t.regs.get? .x15 = some (y))
    (in6 : t.regs.get? .x16 = some (v)) :
    ∃ u, Segment c.base c.caller t (publishIncEvents c) u ∧ At c p s u (c.base+740) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some ((x + 1)) ∧
      u.regs.get? .x15 = some ((y + 1)) ∧
      u.regs.get? .x16 = some ((v - 1)) := by
  let m182 := t
  have l182 : Live c p s m182 182 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p182_14 : m182.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m182,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex182 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 182 m182) _ (.Regidx 14) (.Regidx 14) .ADDI (x) 1
    (reg14 _ _ ((prepare_read (by decide)).trans p182_14)) (put14 _ _)
  let m183 := advanceRegister c.base 182 m182 .x14 ((x + 1))
  obtain ⟨h182,l183⟩ := l182.writeReg (j:=183) e .x14 ((x + 1)) rfl (by decide) rfl ex182
  have r182 : Recorded c (event c.base 182) m182 m183 := h182.recorded rfl
  have p183_15 : m183.regs.get? .x15 = some (y) := by
    simp (disch := decide) only [m183,m182,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex183 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 183 m183) _ (.Regidx 15) (.Regidx 15) .ADDI (y) 1
    (reg15 _ _ ((prepare_read (by decide)).trans p183_15)) (put15 _ _)
  let m184 := advanceRegister c.base 183 m183 .x15 ((y + 1))
  obtain ⟨h183,l184⟩ := l183.writeReg (j:=184) e .x15 ((y + 1)) rfl (by decide) rfl ex183
  have r183 : Recorded c (event c.base 183) m183 m184 := h183.recorded rfl
  have p184_16 : m184.regs.get? .x16 = some (v) := by
    simp (disch := decide) only [m184,m183,m182,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex184 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 184 m184) _ (.Regidx 16) (.Regidx 16) .ADDI (v) 4095
    (reg16 _ _ ((prepare_read (by decide)).trans p184_16)) (put16 _ _)
  have subOne (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4095 = a - 1 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [subOne] at ex184
  let m185 := advanceRegister c.base 184 m184 .x16 ((v - 1))
  obtain ⟨h184,l185⟩ := l184.writeReg (j:=185) e .x16 ((v - 1)) rfl (by decide) rfl ex184
  have r184 : Recorded c (event c.base 184) m184 m185 := h184.recorded rfl
  have fr183 : Same c p s m183 := Same.advance h.frame c.base 182 .x14 ((x + 1))
  have fr184 : Same c p s m184 := Same.advance fr183 c.base 183 .x15 ((y + 1))
  have fr185 : Same c p s m185 := Same.advance fr184 c.base 184 .x16 ((v - 1))
  have mem : view p m185 = (view p t) := by
    simp only [m185,m184,m183,m182,kept_view,store_view e]
  have saved : Slots c s (view p m185) := by
    simp only [mem]
    exact h.saved
  refine ⟨m185,(r182 (r183 (r184 (.done _)))),⟨⟨l185.stable,fr185,saved⟩,l185.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m185,m184,m183,m182,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]


end Libp2p.RpcPartial.RISCV64
