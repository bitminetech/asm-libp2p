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

theorem offMeshYes (e : Boundary c p s) (h : At c p s t (c.base+772))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (offMeshEvents c) u ∧ At c p s u (c.base+840) ∧
      (view p u) = (view p t) := by
  let m193 := t
  have l193 : Live c p s m193 193 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p193_16 : m193.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m193,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run193 := (stepBranch (j:=210) (k:=194) e l193 68
    (.Regidx 16) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p193_16)) rfl).1
  have test193 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test193] at run193
  let m210 := redirect c.base 193 210 m193
  obtain ⟨h193,l210⟩ := l193.taken (j:=210) e run193
  have r193 : Recorded c (event c.base 193) m193 m210 := h193.recorded rfl
  refine ⟨m210,(r193 (.done _)),⟨⟨l210.stable,h.frame,h.saved⟩,l210.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m210,m193,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem offMeshNo (e : Boundary c p s) (h : At c p s t (c.base+772))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (offMeshEvents c) u ∧ At c p s u (c.base+776) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 := by
  let m193 := t
  have l193 : Live c p s m193 193 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p193_16 : m193.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m193,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run193 := (stepBranch (j:=210) (k:=194) e l193 68
    (.Regidx 16) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p193_16)) rfl).1
  have test193 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test193] at run193
  let m194 := proceed c.base 193 m193
  obtain ⟨h193,l194⟩ := l193.fall (j:=194) e rfl run193
  have r193 : Recorded c (event c.base 193) m193 m194 := h193.recorded rfl
  refine ⟨m194,(r193 (.done _)),⟨⟨l194.stable,h.frame,h.saved⟩,l194.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m194,m193,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem keepRowYes (e : Boundary c p s) (h : At c p s t (c.base+916))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (keepRowEvents c) u ∧ At c p s u (c.base+924) ∧
      (view p u) = (view p t) := by
  let m229 := t
  have l229 : Live c p s m229 229 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p229_14 : m229.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m229,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run229 := (stepBranch (j:=231) (k:=230) e l229 8
    (.Regidx 14) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p229_14)) rfl).1
  have test229 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test229] at run229
  let m231 := redirect c.base 229 231 m229
  obtain ⟨h229,l231⟩ := l229.taken (j:=231) e run229
  have r229 : Recorded c (event c.base 229) m229 m231 := h229.recorded rfl
  refine ⟨m231,(r229 (.done _)),⟨⟨l231.stable,h.frame,h.saved⟩,l231.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m231,m229,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]

theorem keepRowNo (e : Boundary c p s) (h : At c p s t (c.base+916))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (keepRowEvents c) u ∧ At c p s u (c.base+920) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x11 = t.regs.get? .x11 ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m229 := t
  have l229 : Live c p s m229 229 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p229_14 : m229.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m229,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run229 := (stepBranch (j:=231) (k:=230) e l229 8
    (.Regidx 14) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p229_14)) rfl).1
  have test229 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test229] at run229
  let m230 := proceed c.base 229 m229
  obtain ⟨h229,l230⟩ := l229.fall (j:=230) e rfl run229
  have r229 : Recorded c (event c.base 229) m229 m230 := h229.recorded rfl
  refine ⟨m230,(r229 (.done _)),⟨⟨l230.stable,h.frame,h.saved⟩,l230.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m230,m229,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


end Libp2p.RpcSub.RISCV64
