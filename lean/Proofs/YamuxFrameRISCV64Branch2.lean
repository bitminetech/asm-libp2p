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

theorem enoughYes (e : Boundary c p s) (h : At c p s t (c.base+412))
    (in7 : t.regs.get? .x17 = some (x))
    (in6 : t.regs.get? .x16 = some (y)) (ok : y ≤ x) :
    ∃ u, Segment c.base c.caller t (enoughEvents c) u ∧ At c p s u (c.base+420) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x13 = t.regs.get? .x13 ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m103 := t
  have l103 : Live c p s m103 103 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p103_17 : m103.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m103,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,in6,show (7:Word) = 7#64 from rfl]
  have p103_16 : m103.regs.get? .x16 = some (y) := by
    simp (disch := decide) only [m103,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,in6,show (7:Word) = 7#64 from rfl]
  have run103 := (stepBranch (j:=105) (k:=104) e l103 8
    (.Regidx 17) (.Regidx 16) .BGEU (x) (y) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p103_17)) (reg16 _ _ ((prepare_read (by decide)).trans p103_16))).1
  have test103 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (y) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test103] at run103
  let m105 := redirect c.base 103 105 m103
  obtain ⟨h103,l105⟩ := l103.taken (j:=105) e run103
  have r103 : Recorded c (event c.base 103) m103 m105 := h103.recorded rfl
  refine ⟨m105,(r103 (.done _)),⟨⟨l105.stable,h.frame,h.saved⟩,l105.pc,?_⟩,rfl,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m105,m103,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,in6]

theorem enoughNo (e : Boundary c p s) (h : At c p s t (c.base+412))
    (in7 : t.regs.get? .x17 = some (x))
    (in6 : t.regs.get? .x16 = some (y)) (ok : x < y) :
    ∃ u, Segment c.base c.caller t (enoughEvents c) u ∧ At c p s u (c.base+416) ∧
      (view p u) = (view p t) := by
  let m103 := t
  have l103 : Live c p s m103 103 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p103_17 : m103.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m103,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,in6,show (7:Word) = 7#64 from rfl]
  have p103_16 : m103.regs.get? .x16 = some (y) := by
    simp (disch := decide) only [m103,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,in6,show (7:Word) = 7#64 from rfl]
  have run103 := (stepBranch (j:=105) (k:=104) e l103 8
    (.Regidx 17) (.Regidx 16) .BGEU (x) (y) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p103_17)) (reg16 _ _ ((prepare_read (by decide)).trans p103_16))).1
  have test103 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (y) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test103] at run103
  let m104 := proceed c.base 103 m103
  obtain ⟨h103,l104⟩ := l103.fall (j:=104) e rfl run103
  have r103 : Recorded c (event c.base 103) m103 m104 := h103.recorded rfl
  refine ⟨m104,(r103 (.done _)),⟨⟨l104.stable,h.frame,h.saved⟩,l104.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m104,m103,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,in6]


theorem overflowYes (e : Boundary c p s) (h : At c p s t (c.base+416)) :
    ∃ u, Segment c.base c.caller t (overflowEvents c) u ∧ At c p s u (c.base+980) ∧
      (view p u) = (view p t) := by
  let m104 := t
  have l104 : Live c p s m104 104 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m245 := redirect c.base 104 245 m104
  obtain ⟨h104,l245⟩ := stepJump (j:=245) e l104 564 rfl rfl
  have r104 : Recorded c (event c.base 104) m104 m245 := h104.recorded rfl
  refine ⟨m245,(r104 (.done _)),⟨⟨l245.stable,h.frame,h.saved⟩,l245.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m245,m104,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem hasDataYes (e : Boundary c p s) (h : At c p s t (c.base+424))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (hasDataEvents c) u ∧ At c p s u (c.base+1000) ∧
      (view p u) = (view p t) := by
  let m106 := t
  have l106 : Live c p s m106 106 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p106_16 : m106.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m106,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run106 := (stepBranch (j:=250) (k:=107) e l106 576
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p106_16)) rfl).1
  have test106 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test106] at run106
  let m250 := redirect c.base 106 250 m106
  obtain ⟨h106,l250⟩ := l106.taken (j:=250) e run106
  have r106 : Recorded c (event c.base 106) m106 m250 := h106.recorded rfl
  refine ⟨m250,(r106 (.done _)),⟨⟨l250.stable,h.frame,h.saved⟩,l250.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m250,m106,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem hasDataNo (e : Boundary c p s) (h : At c p s t (c.base+424))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (hasDataEvents c) u ∧ At c p s u (c.base+428) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x13 = t.regs.get? .x13 ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m106 := t
  have l106 : Live c p s m106 106 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p106_16 : m106.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m106,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run106 := (stepBranch (j:=250) (k:=107) e l106 576
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p106_16)) rfl).1
  have test106 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test106] at run106
  let m107 := proceed c.base 106 m106
  obtain ⟨h106,l107⟩ := l106.fall (j:=107) e rfl run106
  have r106 : Recorded c (event c.base 106) m106 m107 := h106.recorded rfl
  refine ⟨m107,(r106 (.done _)),⟨⟨l107.stable,h.frame,h.saved⟩,l107.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m107,m106,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem afterDataYes (e : Boundary c p s) (h : At c p s t (c.base+428)) :
    ∃ u, Segment c.base c.caller t (afterDataEvents c) u ∧ At c p s u (c.base+444) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x13 = t.regs.get? .x13 ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m107 := t
  have l107 : Live c p s m107 107 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m111 := redirect c.base 107 111 m107
  obtain ⟨h107,l111⟩ := stepJump (j:=111) e l107 16 rfl rfl
  have r107 : Recorded c (event c.base 107) m107 m111 := h107.recorded rfl
  refine ⟨m111,(r107 (.done _)),⟨⟨l111.stable,h.frame,h.saved⟩,l111.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m111,m107,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.YamuxFrame.RISCV64
