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

theorem otherKindYes (e : Boundary c p s) (h : At c p s t (c.base+712))
    (in6 : t.regs.get? .x16 = some (x)) (ok : 2#64 ≤ x) :
    ∃ u, Segment c.base c.caller t (otherKindEvents c) u ∧ At c p s u (c.base+780) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 := by
  let m178 := t
  have l178 : Live c p s m178 178 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex178 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 178 m178) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m179 := advanceRegister c.base 178 m178 .x5 (2#64)
  obtain ⟨h178,l179⟩ := l178.writeReg (j:=179) e .x5 (2#64) rfl (by decide) rfl ex178
  have r178 : Recorded c (event c.base 178) m178 m179 := h178.recorded rfl
  have p179_16 : m179.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m179,m178,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p179_5 : m179.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m179,m178,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run179 := (stepBranch (j:=195) (k:=180) e l179 64
    (.Regidx 16) (.Regidx 5) .BGEU (x) (2#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p179_16)) (reg5 _ _ ((prepare_read (by decide)).trans p179_5))).1
  have test179 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (2#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test179] at run179
  let m195 := redirect c.base 179 195 m179
  obtain ⟨h179,l195⟩ := l179.taken (j:=195) e run179
  have r179 : Recorded c (event c.base 179) m179 m195 := h179.recorded rfl
  refine ⟨m195,(r178 (r179 (.done _))),⟨⟨l195.stable,h.frame,h.saved⟩,l195.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m195,m179,m178,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem otherKindNo (e : Boundary c p s) (h : At c p s t (c.base+712))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x < 2#64) :
    ∃ u, Segment c.base c.caller t (otherKindEvents c) u ∧ At c p s u (c.base+720) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x13 = t.regs.get? .x13 := by
  let m178 := t
  have l178 : Live c p s m178 178 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex178 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 178 m178) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m179 := advanceRegister c.base 178 m178 .x5 (2#64)
  obtain ⟨h178,l179⟩ := l178.writeReg (j:=179) e .x5 (2#64) rfl (by decide) rfl ex178
  have r178 : Recorded c (event c.base 178) m178 m179 := h178.recorded rfl
  have p179_16 : m179.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m179,m178,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p179_5 : m179.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m179,m178,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run179 := (stepBranch (j:=195) (k:=180) e l179 64
    (.Regidx 16) (.Regidx 5) .BGEU (x) (2#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p179_16)) (reg5 _ _ ((prepare_read (by decide)).trans p179_5))).1
  have test179 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (2#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test179] at run179
  let m180 := proceed c.base 179 m179
  obtain ⟨h179,l180⟩ := l179.fall (j:=180) e rfl run179
  have r179 : Recorded c (event c.base 179) m179 m180 := h179.recorded rfl
  refine ⟨m180,(r178 (r179 (.done _))),⟨⟨l180.stable,h.frame,h.saved⟩,l180.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m180,m179,m178,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem noPeerYes (e : Boundary c p s) (h : At c p s t (c.base+724))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (noPeerEvents c) u ∧ At c p s u (c.base+780) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 := by
  let m181 := t
  have l181 : Live c p s m181 181 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex181 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 181 m181) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m182 := advanceRegister c.base 181 m181 .x5 (18446744073709551615#64)
  obtain ⟨h181,l182⟩ := l181.writeReg (j:=182) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex181
  have r181 : Recorded c (event c.base 181) m181 m182 := h181.recorded rfl
  have p182_16 : m182.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m182,m181,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p182_5 : m182.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m182,m181,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run182 := (stepBranch (j:=195) (k:=183) e l182 52
    (.Regidx 16) (.Regidx 5) .BEQ (x) (18446744073709551615#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p182_16)) (reg5 _ _ ((prepare_read (by decide)).trans p182_5))).1
  have test182 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (18446744073709551615#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test182] at run182
  let m195 := redirect c.base 182 195 m182
  obtain ⟨h182,l195⟩ := l182.taken (j:=195) e run182
  have r182 : Recorded c (event c.base 182) m182 m195 := h182.recorded rfl
  refine ⟨m195,(r181 (r182 (.done _))),⟨⟨l195.stable,h.frame,h.saved⟩,l195.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m195,m182,m181,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem noPeerNo (e : Boundary c p s) (h : At c p s t (c.base+724))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (noPeerEvents c) u ∧ At c p s u (c.base+732) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m181 := t
  have l181 : Live c p s m181 181 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex181 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 181 m181) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m182 := advanceRegister c.base 181 m181 .x5 (18446744073709551615#64)
  obtain ⟨h181,l182⟩ := l181.writeReg (j:=182) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex181
  have r181 : Recorded c (event c.base 181) m181 m182 := h181.recorded rfl
  have p182_16 : m182.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m182,m181,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p182_5 : m182.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m182,m181,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run182 := (stepBranch (j:=195) (k:=183) e l182 52
    (.Regidx 16) (.Regidx 5) .BEQ (x) (18446744073709551615#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p182_16)) (reg5 _ _ ((prepare_read (by decide)).trans p182_5))).1
  have test182 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (18446744073709551615#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test182] at run182
  let m183 := proceed c.base 182 m182
  obtain ⟨h182,l183⟩ := l182.fall (j:=183) e rfl run182
  have r182 : Recorded c (event c.base 182) m182 m183 := h182.recorded rfl
  refine ⟨m183,(r181 (r182 (.done _))),⟨⟨l183.stable,h.frame,h.saved⟩,l183.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m183,m182,m181,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem afterFinishYes (e : Boundary c p s) (h : At c p s t (c.base+792)) :
    ∃ u, Segment c.base c.caller t (afterFinishEvents c) u ∧ At c p s u (c.base+1000) ∧
      (view p u) = (view p t) := by
  let m198 := t
  have l198 : Live c p s m198 198 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m250 := redirect c.base 198 250 m198
  obtain ⟨h198,l250⟩ := stepJump (j:=250) e l198 208 rfl rfl
  have r198 : Recorded c (event c.base 198) m198 m250 := h198.recorded rfl
  refine ⟨m250,(r198 (.done _)),⟨⟨l250.stable,h.frame,h.saved⟩,l250.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m250,m198,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.YamuxFrame.RISCV64
