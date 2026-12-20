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

theorem stageInc (e : Boundary c p s)
    (h : At c p s t (c.base+340))
    (in4 : t.regs.get? .x14 = some (x))
    (in5 : t.regs.get? .x15 = some (y))
    (in6 : t.regs.get? .x16 = some (v)) :
    ∃ u, Segment c.base c.caller t (stageIncEvents c) u ∧ At c p s u (c.base+352) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some ((x + 1)) ∧
      u.regs.get? .x15 = some ((y + 1)) ∧
      u.regs.get? .x16 = some ((v - 1)) := by
  let m85 := t
  have l85 : Live c p s m85 85 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p85_14 : m85.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m85,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex85 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 85 m85) _ (.Regidx 14) (.Regidx 14) .ADDI (x) 1
    (reg14 _ _ ((prepare_read (by decide)).trans p85_14)) (put14 _ _)
  let m86 := advanceRegister c.base 85 m85 .x14 ((x + 1))
  obtain ⟨h85,l86⟩ := l85.writeReg (j:=86) e .x14 ((x + 1)) rfl (by decide) rfl ex85
  have r85 : Recorded c (event c.base 85) m85 m86 := h85.recorded rfl
  have p86_15 : m86.regs.get? .x15 = some (y) := by
    simp (disch := decide) only [m86,m85,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex86 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 86 m86) _ (.Regidx 15) (.Regidx 15) .ADDI (y) 1
    (reg15 _ _ ((prepare_read (by decide)).trans p86_15)) (put15 _ _)
  let m87 := advanceRegister c.base 86 m86 .x15 ((y + 1))
  obtain ⟨h86,l87⟩ := l86.writeReg (j:=87) e .x15 ((y + 1)) rfl (by decide) rfl ex86
  have r86 : Recorded c (event c.base 86) m86 m87 := h86.recorded rfl
  have p87_16 : m87.regs.get? .x16 = some (v) := by
    simp (disch := decide) only [m87,m86,m85,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex87 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 87 m87) _ (.Regidx 16) (.Regidx 16) .ADDI (v) 4095
    (reg16 _ _ ((prepare_read (by decide)).trans p87_16)) (put16 _ _)
  have subOne (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4095 = a - 1 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [subOne] at ex87
  let m88 := advanceRegister c.base 87 m87 .x16 ((v - 1))
  obtain ⟨h87,l88⟩ := l87.writeReg (j:=88) e .x16 ((v - 1)) rfl (by decide) rfl ex87
  have r87 : Recorded c (event c.base 87) m87 m88 := h87.recorded rfl
  have fr86 : Same c p s m86 := Same.advance h.frame c.base 85 .x14 ((x + 1))
  have fr87 : Same c p s m87 := Same.advance fr86 c.base 86 .x15 ((y + 1))
  have fr88 : Same c p s m88 := Same.advance fr87 c.base 87 .x16 ((v - 1))
  have mem : view p m88 = (view p t) := by
    simp only [m88,m87,m86,m85,kept_view,store_view e]
  have saved : Slots c s (view p m88) := by
    simp only [mem]
    exact h.saved
  refine ⟨m88,(r85 (r86 (r87 (.done _)))),⟨⟨l88.stable,fr88,saved⟩,l88.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m88,m87,m86,m85,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]


theorem copyDataInc (e : Boundary c p s)
    (h : At c p s t (c.base+744))
    (in4 : t.regs.get? .x14 = some (x))
    (in5 : t.regs.get? .x15 = some (y))
    (in6 : t.regs.get? .x16 = some (v)) :
    ∃ u, Segment c.base c.caller t (copyDataIncEvents c) u ∧ At c p s u (c.base+756) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some ((x + 1)) ∧
      u.regs.get? .x15 = some ((y + 1)) ∧
      u.regs.get? .x16 = some ((v - 1)) := by
  let m186 := t
  have l186 : Live c p s m186 186 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p186_14 : m186.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m186,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex186 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 186 m186) _ (.Regidx 14) (.Regidx 14) .ADDI (x) 1
    (reg14 _ _ ((prepare_read (by decide)).trans p186_14)) (put14 _ _)
  let m187 := advanceRegister c.base 186 m186 .x14 ((x + 1))
  obtain ⟨h186,l187⟩ := l186.writeReg (j:=187) e .x14 ((x + 1)) rfl (by decide) rfl ex186
  have r186 : Recorded c (event c.base 186) m186 m187 := h186.recorded rfl
  have p187_15 : m187.regs.get? .x15 = some (y) := by
    simp (disch := decide) only [m187,m186,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex187 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 187 m187) _ (.Regidx 15) (.Regidx 15) .ADDI (y) 1
    (reg15 _ _ ((prepare_read (by decide)).trans p187_15)) (put15 _ _)
  let m188 := advanceRegister c.base 187 m187 .x15 ((y + 1))
  obtain ⟨h187,l188⟩ := l187.writeReg (j:=188) e .x15 ((y + 1)) rfl (by decide) rfl ex187
  have r187 : Recorded c (event c.base 187) m187 m188 := h187.recorded rfl
  have p188_16 : m188.regs.get? .x16 = some (v) := by
    simp (disch := decide) only [m188,m187,m186,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex188 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 188 m188) _ (.Regidx 16) (.Regidx 16) .ADDI (v) 4095
    (reg16 _ _ ((prepare_read (by decide)).trans p188_16)) (put16 _ _)
  have subOne (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4095 = a - 1 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [subOne] at ex188
  let m189 := advanceRegister c.base 188 m188 .x16 ((v - 1))
  obtain ⟨h188,l189⟩ := l188.writeReg (j:=189) e .x16 ((v - 1)) rfl (by decide) rfl ex188
  have r188 : Recorded c (event c.base 188) m188 m189 := h188.recorded rfl
  have fr187 : Same c p s m187 := Same.advance h.frame c.base 186 .x14 ((x + 1))
  have fr188 : Same c p s m188 := Same.advance fr187 c.base 187 .x15 ((y + 1))
  have fr189 : Same c p s m189 := Same.advance fr188 c.base 188 .x16 ((v - 1))
  have mem : view p m189 = (view p t) := by
    simp only [m189,m188,m187,m186,kept_view,store_view e]
  have saved : Slots c s (view p m189) := by
    simp only [mem]
    exact h.saved
  refine ⟨m189,(r186 (r187 (r188 (.done _)))),⟨⟨l189.stable,fr189,saved⟩,l189.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m189,m188,m187,m186,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]


theorem publishInc (e : Boundary c p s)
    (h : At c p s t (c.base+976))
    (in4 : t.regs.get? .x14 = some (x))
    (in5 : t.regs.get? .x15 = some (y))
    (in6 : t.regs.get? .x16 = some (v)) :
    ∃ u, Segment c.base c.caller t (publishIncEvents c) u ∧ At c p s u (c.base+988) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some ((x + 1)) ∧
      u.regs.get? .x15 = some ((y + 1)) ∧
      u.regs.get? .x16 = some ((v - 1)) := by
  let m244 := t
  have l244 : Live c p s m244 244 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p244_14 : m244.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m244,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex244 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 244 m244) _ (.Regidx 14) (.Regidx 14) .ADDI (x) 1
    (reg14 _ _ ((prepare_read (by decide)).trans p244_14)) (put14 _ _)
  let m245 := advanceRegister c.base 244 m244 .x14 ((x + 1))
  obtain ⟨h244,l245⟩ := l244.writeReg (j:=245) e .x14 ((x + 1)) rfl (by decide) rfl ex244
  have r244 : Recorded c (event c.base 244) m244 m245 := h244.recorded rfl
  have p245_15 : m245.regs.get? .x15 = some (y) := by
    simp (disch := decide) only [m245,m244,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex245 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 245 m245) _ (.Regidx 15) (.Regidx 15) .ADDI (y) 1
    (reg15 _ _ ((prepare_read (by decide)).trans p245_15)) (put15 _ _)
  let m246 := advanceRegister c.base 245 m245 .x15 ((y + 1))
  obtain ⟨h245,l246⟩ := l245.writeReg (j:=246) e .x15 ((y + 1)) rfl (by decide) rfl ex245
  have r245 : Recorded c (event c.base 245) m245 m246 := h245.recorded rfl
  have p246_16 : m246.regs.get? .x16 = some (v) := by
    simp (disch := decide) only [m246,m245,m244,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex246 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 246 m246) _ (.Regidx 16) (.Regidx 16) .ADDI (v) 4095
    (reg16 _ _ ((prepare_read (by decide)).trans p246_16)) (put16 _ _)
  have subOne (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4095 = a - 1 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [subOne] at ex246
  let m247 := advanceRegister c.base 246 m246 .x16 ((v - 1))
  obtain ⟨h246,l247⟩ := l246.writeReg (j:=247) e .x16 ((v - 1)) rfl (by decide) rfl ex246
  have r246 : Recorded c (event c.base 246) m246 m247 := h246.recorded rfl
  have fr245 : Same c p s m245 := Same.advance h.frame c.base 244 .x14 ((x + 1))
  have fr246 : Same c p s m246 := Same.advance fr245 c.base 245 .x15 ((y + 1))
  have fr247 : Same c p s m247 := Same.advance fr246 c.base 246 .x16 ((v - 1))
  have mem : view p m247 = (view p t) := by
    simp only [m247,m246,m245,m244,kept_view,store_view e]
  have saved : Slots c s (view p m247) := by
    simp only [mem]
    exact h.saved
  refine ⟨m247,(r244 (r245 (r246 (.done _)))),⟨⟨l247.stable,fr247,saved⟩,l247.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m247,m246,m245,m244,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]


end Libp2p.RpcMsg.RISCV64
