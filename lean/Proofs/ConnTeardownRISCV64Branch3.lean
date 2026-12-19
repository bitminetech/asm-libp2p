import Models.ConnTeardownRISCV64Events
import Proofs.ConnTeardownRISCV64Scratch
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
theorem inboundYes (e : Boundary c p s) (h : At c p s t (c.base+668))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (inboundEvents c) u ∧ At c p s u (c.base+776) ∧
      (view p u) = (view p t) := by
  let m167 := t
  have l167 : Live c p s m167 167 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p167_15 : m167.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m167,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run167 := (stepBranch (j:=194) (k:=168) e l167 108
    (.Regidx 15) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p167_15)) rfl).1
  have test167 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test167] at run167
  let m194 := redirect c.base 167 194 m167
  obtain ⟨h167,l194⟩ := l167.taken (j:=194) e run167
  have r167 : Recorded c (event c.base 167) m167 m194 := h167.recorded rfl
  refine ⟨m194,(r167 (.done _)),⟨⟨l194.stable,h.frame,h.saved⟩,l194.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m194,m167,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem inboundNo (e : Boundary c p s) (h : At c p s t (c.base+668))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (inboundEvents c) u ∧ At c p s u (c.base+672) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x13 = t.regs.get? .x13 ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m167 := t
  have l167 : Live c p s m167 167 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p167_15 : m167.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m167,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run167 := (stepBranch (j:=194) (k:=168) e l167 108
    (.Regidx 15) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p167_15)) rfl).1
  have test167 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test167] at run167
  let m168 := proceed c.base 167 m167
  obtain ⟨h167,l168⟩ := l167.fall (j:=168) e rfl run167
  have r167 : Recorded c (event c.base 167) m167 m168 := h167.recorded rfl
  refine ⟨m168,(r167 (.done _)),⟨⟨l168.stable,h.frame,h.saved⟩,l168.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m168,m167,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem alreadyYes (e : Boundary c p s) (h : At c p s t (c.base+680))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (alreadyEvents c) u ∧ At c p s u (c.base+776) ∧
      (view p u) = (view p t) := by
  let m170 := t
  have l170 : Live c p s m170 170 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p170_15 : m170.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m170,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run170 := (stepBranch (j:=194) (k:=171) e l170 96
    (.Regidx 15) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p170_15)) rfl).1
  have test170 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test170] at run170
  let m194 := redirect c.base 170 194 m170
  obtain ⟨h170,l194⟩ := l170.taken (j:=194) e run170
  have r170 : Recorded c (event c.base 170) m170 m194 := h170.recorded rfl
  refine ⟨m194,(r170 (.done _)),⟨⟨l194.stable,h.frame,h.saved⟩,l194.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m194,m170,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem alreadyNo (e : Boundary c p s) (h : At c p s t (c.base+680))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (alreadyEvents c) u ∧ At c p s u (c.base+684) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x13 = t.regs.get? .x13 ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m170 := t
  have l170 : Live c p s m170 170 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p170_15 : m170.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m170,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run170 := (stepBranch (j:=194) (k:=171) e l170 96
    (.Regidx 15) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p170_15)) rfl).1
  have test170 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test170] at run170
  let m171 := proceed c.base 170 m170
  obtain ⟨h170,l171⟩ := l170.fall (j:=171) e rfl run170
  have r170 : Recorded c (event c.base 170) m170 m171 := h170.recorded rfl
  refine ⟨m171,(r170 (.done _)),⟨⟨l171.stable,h.frame,h.saved⟩,l171.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m171,m170,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem fullYes (e : Boundary c p s) (h : At c p s t (c.base+720))
    (instatus : t.regs.get? .x10 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (fullEvents c) u ∧ At c p s u (c.base+776) ∧
      (view p u) = (view p t) := by
  let m180 := t
  have l180 : Live c p s m180 180 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p180_10 : m180.regs.get? .x10 = some (x) := by
    simp (disch := decide) only [m180,advance_known,advance_other,store_other,redirected,proceeded,h.stack,instatus,show (7:Word) = 7#64 from rfl]
  have run180 := (stepBranch (j:=194) (k:=181) e l180 56
    (.Regidx 10) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg10 _ _ ((prepare_read (by decide)).trans p180_10)) rfl).1
  have test180 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test180] at run180
  let m194 := redirect c.base 180 194 m180
  obtain ⟨h180,l194⟩ := l180.taken (j:=194) e run180
  have r180 : Recorded c (event c.base 180) m180 m194 := h180.recorded rfl
  refine ⟨m194,(r180 (.done _)),⟨⟨l194.stable,h.frame,h.saved⟩,l194.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m194,m180,advance_known,advance_other,store_other,redirected,proceeded,h.stack,instatus]

theorem fullNo (e : Boundary c p s) (h : At c p s t (c.base+720))
    (instatus : t.regs.get? .x10 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (fullEvents c) u ∧ At c p s u (c.base+724) ∧
      (view p u) = (view p t) := by
  let m180 := t
  have l180 : Live c p s m180 180 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p180_10 : m180.regs.get? .x10 = some (x) := by
    simp (disch := decide) only [m180,advance_known,advance_other,store_other,redirected,proceeded,h.stack,instatus,show (7:Word) = 7#64 from rfl]
  have run180 := (stepBranch (j:=194) (k:=181) e l180 56
    (.Regidx 10) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg10 _ _ ((prepare_read (by decide)).trans p180_10)) rfl).1
  have test180 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test180] at run180
  let m181 := proceed c.base 180 m180
  obtain ⟨h180,l181⟩ := l180.fall (j:=181) e rfl run180
  have r180 : Recorded c (event c.base 180) m180 m181 := h180.recorded rfl
  refine ⟨m181,(r180 (.done _)),⟨⟨l181.stable,h.frame,h.saved⟩,l181.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m181,m180,advance_known,advance_other,store_other,redirected,proceeded,h.stack,instatus]


end Libp2p.ConnTeardown.RISCV64
