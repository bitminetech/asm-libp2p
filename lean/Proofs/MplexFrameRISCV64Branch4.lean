import Models.MplexFrameRISCV64Events
import Proofs.MplexFrameRISCV64Scratch
noncomputable section

namespace Libp2p.MplexFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem otherKindYes (e : Boundary c p s) (h : At c p s t (c.base+632))
    (in6 : t.regs.get? .x16 = some (x)) (ok : 2#64 ≤ x) :
    ∃ u, Segment c.base c.caller t (otherKindEvents c) u ∧ At c p s u (c.base+700) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 := by
  let m158 := t
  have l158 : Live c p s m158 158 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex158 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 158 m158) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m159 := advanceRegister c.base 158 m158 .x5 (2#64)
  obtain ⟨h158,l159⟩ := l158.writeReg (j:=159) e .x5 (2#64) rfl (by decide) rfl ex158
  have r158 : Recorded c (event c.base 158) m158 m159 := h158.recorded rfl
  have p159_16 : m159.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m159,m158,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p159_5 : m159.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m159,m158,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run159 := (stepBranch (j:=175) (k:=160) e l159 64
    (.Regidx 16) (.Regidx 5) .BGEU (x) (2#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p159_16)) (reg5 _ _ ((prepare_read (by decide)).trans p159_5))).1
  have test159 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (2#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test159] at run159
  let m175 := redirect c.base 159 175 m159
  obtain ⟨h159,l175⟩ := l159.taken (j:=175) e run159
  have r159 : Recorded c (event c.base 159) m159 m175 := h159.recorded rfl
  refine ⟨m175,(r158 (r159 (.done _))),⟨⟨l175.stable,h.frame,h.saved⟩,l175.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m175,m159,m158,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem otherKindNo (e : Boundary c p s) (h : At c p s t (c.base+632))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x < 2#64) :
    ∃ u, Segment c.base c.caller t (otherKindEvents c) u ∧ At c p s u (c.base+640) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x13 = t.regs.get? .x13 := by
  let m158 := t
  have l158 : Live c p s m158 158 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex158 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 158 m158) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m159 := advanceRegister c.base 158 m158 .x5 (2#64)
  obtain ⟨h158,l159⟩ := l158.writeReg (j:=159) e .x5 (2#64) rfl (by decide) rfl ex158
  have r158 : Recorded c (event c.base 158) m158 m159 := h158.recorded rfl
  have p159_16 : m159.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m159,m158,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p159_5 : m159.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m159,m158,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run159 := (stepBranch (j:=175) (k:=160) e l159 64
    (.Regidx 16) (.Regidx 5) .BGEU (x) (2#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p159_16)) (reg5 _ _ ((prepare_read (by decide)).trans p159_5))).1
  have test159 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (2#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test159] at run159
  let m160 := proceed c.base 159 m159
  obtain ⟨h159,l160⟩ := l159.fall (j:=160) e rfl run159
  have r159 : Recorded c (event c.base 159) m159 m160 := h159.recorded rfl
  refine ⟨m160,(r158 (r159 (.done _))),⟨⟨l160.stable,h.frame,h.saved⟩,l160.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m160,m159,m158,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem noPeerYes (e : Boundary c p s) (h : At c p s t (c.base+644))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (noPeerEvents c) u ∧ At c p s u (c.base+700) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 := by
  let m161 := t
  have l161 : Live c p s m161 161 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex161 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 161 m161) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m162 := advanceRegister c.base 161 m161 .x5 (18446744073709551615#64)
  obtain ⟨h161,l162⟩ := l161.writeReg (j:=162) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex161
  have r161 : Recorded c (event c.base 161) m161 m162 := h161.recorded rfl
  have p162_16 : m162.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m162,m161,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p162_5 : m162.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m162,m161,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run162 := (stepBranch (j:=175) (k:=163) e l162 52
    (.Regidx 16) (.Regidx 5) .BEQ (x) (18446744073709551615#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p162_16)) (reg5 _ _ ((prepare_read (by decide)).trans p162_5))).1
  have test162 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (18446744073709551615#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test162] at run162
  let m175 := redirect c.base 162 175 m162
  obtain ⟨h162,l175⟩ := l162.taken (j:=175) e run162
  have r162 : Recorded c (event c.base 162) m162 m175 := h162.recorded rfl
  refine ⟨m175,(r161 (r162 (.done _))),⟨⟨l175.stable,h.frame,h.saved⟩,l175.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m175,m162,m161,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem noPeerNo (e : Boundary c p s) (h : At c p s t (c.base+644))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (noPeerEvents c) u ∧ At c p s u (c.base+652) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m161 := t
  have l161 : Live c p s m161 161 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex161 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 161 m161) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m162 := advanceRegister c.base 161 m161 .x5 (18446744073709551615#64)
  obtain ⟨h161,l162⟩ := l161.writeReg (j:=162) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex161
  have r161 : Recorded c (event c.base 161) m161 m162 := h161.recorded rfl
  have p162_16 : m162.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m162,m161,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p162_5 : m162.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m162,m161,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run162 := (stepBranch (j:=175) (k:=163) e l162 52
    (.Regidx 16) (.Regidx 5) .BEQ (x) (18446744073709551615#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p162_16)) (reg5 _ _ ((prepare_read (by decide)).trans p162_5))).1
  have test162 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (18446744073709551615#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test162] at run162
  let m163 := proceed c.base 162 m162
  obtain ⟨h162,l163⟩ := l162.fall (j:=163) e rfl run162
  have r162 : Recorded c (event c.base 162) m162 m163 := h162.recorded rfl
  refine ⟨m163,(r161 (r162 (.done _))),⟨⟨l163.stable,h.frame,h.saved⟩,l163.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m163,m162,m161,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem afterFinishYes (e : Boundary c p s) (h : At c p s t (c.base+712)) :
    ∃ u, Segment c.base c.caller t (afterFinishEvents c) u ∧ At c p s u (c.base+736) ∧
      (view p u) = (view p t) := by
  let m178 := t
  have l178 : Live c p s m178 178 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m184 := redirect c.base 178 184 m178
  obtain ⟨h178,l184⟩ := stepJump (j:=184) e l178 24 rfl rfl
  have r178 : Recorded c (event c.base 178) m178 m184 := h178.recorded rfl
  refine ⟨m184,(r178 (.done _)),⟨⟨l184.stable,h.frame,h.saved⟩,l184.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m184,m178,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.MplexFrame.RISCV64
