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

theorem oddLastYes (e : Boundary c p s) (h : At c p s t (c.base+912))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 2#64) :
    ∃ u, Segment c.base c.caller t (oddLastEvents c) u ∧ At c p s u (c.base+944) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m228 := t
  have l228 : Live c p s m228 228 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex228 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 228 m228) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m229 := advanceRegister c.base 228 m228 .x5 (2#64)
  obtain ⟨h228,l229⟩ := l228.writeReg (j:=229) e .x5 (2#64) rfl (by decide) rfl ex228
  have r228 : Recorded c (event c.base 228) m228 m229 := h228.recorded rfl
  have p229_16 : m229.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m229,m228,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p229_5 : m229.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m229,m228,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run229 := (stepBranch (j:=236) (k:=230) e l229 28
    (.Regidx 16) (.Regidx 5) .BNE (x) (2#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p229_16)) (reg5 _ _ ((prepare_read (by decide)).trans p229_5))).1
  have test229 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (2#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test229] at run229
  let m236 := redirect c.base 229 236 m229
  obtain ⟨h229,l236⟩ := l229.taken (j:=236) e run229
  have r229 : Recorded c (event c.base 229) m229 m236 := h229.recorded rfl
  refine ⟨m236,(r228 (r229 (.done _))),⟨⟨l236.stable,h.frame,h.saved⟩,l236.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m236,m229,m228,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem oddLastNo (e : Boundary c p s) (h : At c p s t (c.base+912))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 2#64) :
    ∃ u, Segment c.base c.caller t (oddLastEvents c) u ∧ At c p s u (c.base+920) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m228 := t
  have l228 : Live c p s m228 228 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex228 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 228 m228) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m229 := advanceRegister c.base 228 m228 .x5 (2#64)
  obtain ⟨h228,l229⟩ := l228.writeReg (j:=229) e .x5 (2#64) rfl (by decide) rfl ex228
  have r228 : Recorded c (event c.base 228) m228 m229 := h228.recorded rfl
  have p229_16 : m229.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m229,m228,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p229_5 : m229.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m229,m228,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run229 := (stepBranch (j:=236) (k:=230) e l229 28
    (.Regidx 16) (.Regidx 5) .BNE (x) (2#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p229_16)) (reg5 _ _ ((prepare_read (by decide)).trans p229_5))).1
  have test229 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (2#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test229] at run229
  let m230 := proceed c.base 229 m229
  obtain ⟨h229,l230⟩ := l229.fall (j:=230) e rfl run229
  have r229 : Recorded c (event c.base 229) m229 m230 := h229.recorded rfl
  refine ⟨m230,(r228 (r229 (.done _))),⟨⟨l230.stable,h.frame,h.saved⟩,l230.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m230,m229,m228,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem thirdQueuedYes (e : Boundary c p s) (h : At c p s t (c.base+940)) :
    ∃ u, Segment c.base c.caller t (thirdQueuedEvents c) u ∧ At c p s u (c.base+968) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m235 := t
  have l235 : Live c p s m235 235 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m242 := redirect c.base 235 242 m235
  obtain ⟨h235,l242⟩ := stepJump (j:=242) e l235 28 rfl rfl
  have r235 : Recorded c (event c.base 235) m235 m242 := h235.recorded rfl
  refine ⟨m242,(r235 (.done _)),⟨⟨l242.stable,h.frame,h.saved⟩,l242.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m242,m235,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem afterPingYes (e : Boundary c p s) (h : At c p s t (c.base+976)) :
    ∃ u, Segment c.base c.caller t (afterPingEvents c) u ∧ At c p s u (c.base+1000) ∧
      (view p u) = (view p t) := by
  let m244 := t
  have l244 : Live c p s m244 244 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m250 := redirect c.base 244 250 m244
  obtain ⟨h244,l250⟩ := stepJump (j:=250) e l244 24 rfl rfl
  have r244 : Recorded c (event c.base 244) m244 m250 := h244.recorded rfl
  refine ⟨m250,(r244 (.done _)),⟨⟨l250.stable,h.frame,h.saved⟩,l250.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m250,m244,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.YamuxFrame.RISCV64
