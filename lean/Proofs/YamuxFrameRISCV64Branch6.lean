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

theorem upperYes (e : Boundary c p s) (h : At c p s t (c.base+848))
    (in6 : t.regs.get? .x16 = some (x)) (ok : 2#64 ≤ x) :
    ∃ u, Segment c.base c.caller t (upperEvents c) u ∧ At c p s u (c.base+912) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m212 := t
  have l212 : Live c p s m212 212 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex212 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 212 m212) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m213 := advanceRegister c.base 212 m212 .x5 (2#64)
  obtain ⟨h212,l213⟩ := l212.writeReg (j:=213) e .x5 (2#64) rfl (by decide) rfl ex212
  have r212 : Recorded c (event c.base 212) m212 m213 := h212.recorded rfl
  have p213_16 : m213.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m213,m212,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p213_5 : m213.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m213,m212,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run213 := (stepBranch (j:=228) (k:=214) e l213 60
    (.Regidx 16) (.Regidx 5) .BGEU (x) (2#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p213_16)) (reg5 _ _ ((prepare_read (by decide)).trans p213_5))).1
  have test213 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (2#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test213] at run213
  let m228 := redirect c.base 213 228 m213
  obtain ⟨h213,l228⟩ := l213.taken (j:=228) e run213
  have r213 : Recorded c (event c.base 213) m213 m228 := h213.recorded rfl
  refine ⟨m228,(r212 (r213 (.done _))),⟨⟨l228.stable,h.frame,h.saved⟩,l228.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m228,m213,m212,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem upperNo (e : Boundary c p s) (h : At c p s t (c.base+848))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x < 2#64) :
    ∃ u, Segment c.base c.caller t (upperEvents c) u ∧ At c p s u (c.base+856) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m212 := t
  have l212 : Live c p s m212 212 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex212 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 212 m212) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m213 := advanceRegister c.base 212 m212 .x5 (2#64)
  obtain ⟨h212,l213⟩ := l212.writeReg (j:=213) e .x5 (2#64) rfl (by decide) rfl ex212
  have r212 : Recorded c (event c.base 212) m212 m213 := h212.recorded rfl
  have p213_16 : m213.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m213,m212,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p213_5 : m213.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m213,m212,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run213 := (stepBranch (j:=228) (k:=214) e l213 60
    (.Regidx 16) (.Regidx 5) .BGEU (x) (2#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p213_16)) (reg5 _ _ ((prepare_read (by decide)).trans p213_5))).1
  have test213 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (2#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test213] at run213
  let m214 := proceed c.base 213 m213
  obtain ⟨h213,l214⟩ := l213.fall (j:=214) e rfl run213
  have r213 : Recorded c (event c.base 213) m213 m214 := h213.recorded rfl
  refine ⟨m214,(r212 (r213 (.done _))),⟨⟨l214.stable,h.frame,h.saved⟩,l214.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m214,m213,m212,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem oddFirstYes (e : Boundary c p s) (h : At c p s t (c.base+856))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (oddFirstEvents c) u ∧ At c p s u (c.base+884) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m214 := t
  have l214 : Live c p s m214 214 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p214_16 : m214.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m214,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run214 := (stepBranch (j:=221) (k:=215) e l214 28
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p214_16)) rfl).1
  have test214 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test214] at run214
  let m221 := redirect c.base 214 221 m214
  obtain ⟨h214,l221⟩ := l214.taken (j:=221) e run214
  have r214 : Recorded c (event c.base 214) m214 m221 := h214.recorded rfl
  refine ⟨m221,(r214 (.done _)),⟨⟨l221.stable,h.frame,h.saved⟩,l221.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m221,m214,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem oddFirstNo (e : Boundary c p s) (h : At c p s t (c.base+856))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (oddFirstEvents c) u ∧ At c p s u (c.base+860) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m214 := t
  have l214 : Live c p s m214 214 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p214_16 : m214.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m214,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run214 := (stepBranch (j:=221) (k:=215) e l214 28
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p214_16)) rfl).1
  have test214 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test214] at run214
  let m215 := proceed c.base 214 m214
  obtain ⟨h214,l215⟩ := l214.fall (j:=215) e rfl run214
  have r214 : Recorded c (event c.base 214) m214 m215 := h214.recorded rfl
  refine ⟨m215,(r214 (.done _)),⟨⟨l215.stable,h.frame,h.saved⟩,l215.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m215,m214,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem firstQueuedYes (e : Boundary c p s) (h : At c p s t (c.base+880)) :
    ∃ u, Segment c.base c.caller t (firstQueuedEvents c) u ∧ At c p s u (c.base+968) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m220 := t
  have l220 : Live c p s m220 220 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m242 := redirect c.base 220 242 m220
  obtain ⟨h220,l242⟩ := stepJump (j:=242) e l220 88 rfl rfl
  have r220 : Recorded c (event c.base 220) m220 m242 := h220.recorded rfl
  refine ⟨m242,(r220 (.done _)),⟨⟨l242.stable,h.frame,h.saved⟩,l242.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m242,m220,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem secondQueuedYes (e : Boundary c p s) (h : At c p s t (c.base+908)) :
    ∃ u, Segment c.base c.caller t (secondQueuedEvents c) u ∧ At c p s u (c.base+968) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m227 := t
  have l227 : Live c p s m227 227 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m242 := redirect c.base 227 242 m227
  obtain ⟨h227,l242⟩ := stepJump (j:=242) e l227 60 rfl rfl
  have r227 : Recorded c (event c.base 227) m227 m242 := h227.recorded rfl
  refine ⟨m242,(r227 (.done _)),⟨⟨l242.stable,h.frame,h.saved⟩,l242.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m242,m227,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.YamuxFrame.RISCV64
