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

theorem copyDataMoreYes (e : Boundary c p s) (h : At c p s t (c.base+756))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (copyDataMoreEvents c) u ∧ At c p s u (c.base+736) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m189 := t
  have l189 : Live c p s m189 189 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p189_16 : m189.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m189,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run189 := (stepBranch (j:=184) (k:=190) e l189 8172
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p189_16)) rfl).1
  have test189 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test189] at run189
  let m184 := redirect c.base 189 184 m189
  obtain ⟨h189,l184⟩ := l189.taken (j:=184) e run189
  have r189 : Recorded c (event c.base 189) m189 m184 := h189.recorded rfl
  refine ⟨m184,(r189 (.done _)),⟨⟨l184.stable,h.frame,h.saved⟩,l184.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m184,m189,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem copyDataMoreNo (e : Boundary c p s) (h : At c p s t (c.base+756))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (copyDataMoreEvents c) u ∧ At c p s u (c.base+760) ∧
      (view p u) = (view p t) := by
  let m189 := t
  have l189 : Live c p s m189 189 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p189_16 : m189.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m189,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run189 := (stepBranch (j:=184) (k:=190) e l189 8172
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p189_16)) rfl).1
  have test189 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test189] at run189
  let m190 := proceed c.base 189 m189
  obtain ⟨h189,l190⟩ := l189.fall (j:=190) e rfl run189
  have r189 : Recorded c (event c.base 189) m189 m190 := h189.recorded rfl
  refine ⟨m190,(r189 (.done _)),⟨⟨l190.stable,h.frame,h.saved⟩,l190.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m190,m189,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem publishMoreYes (e : Boundary c p s) (h : At c p s t (c.base+988))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (publishMoreEvents c) u ∧ At c p s u (c.base+968) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m247 := t
  have l247 : Live c p s m247 247 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p247_16 : m247.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m247,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run247 := (stepBranch (j:=242) (k:=248) e l247 8172
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p247_16)) rfl).1
  have test247 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test247] at run247
  let m242 := redirect c.base 247 242 m247
  obtain ⟨h247,l242⟩ := l247.taken (j:=242) e run247
  have r247 : Recorded c (event c.base 247) m247 m242 := h247.recorded rfl
  refine ⟨m242,(r247 (.done _)),⟨⟨l242.stable,h.frame,h.saved⟩,l242.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m242,m247,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem publishMoreNo (e : Boundary c p s) (h : At c p s t (c.base+988))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (publishMoreEvents c) u ∧ At c p s u (c.base+992) ∧
      (view p u) = (view p t) := by
  let m247 := t
  have l247 : Live c p s m247 247 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p247_16 : m247.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m247,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run247 := (stepBranch (j:=242) (k:=248) e l247 8172
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p247_16)) rfl).1
  have test247 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test247] at run247
  let m248 := proceed c.base 247 m247
  obtain ⟨h247,l248⟩ := l247.fall (j:=248) e rfl run247
  have r247 : Recorded c (event c.base 247) m247 m248 := h247.recorded rfl
  refine ⟨m248,(r247 (.done _)),⟨⟨l248.stable,h.frame,h.saved⟩,l248.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m248,m247,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


end Libp2p.RpcMsg.RISCV64
