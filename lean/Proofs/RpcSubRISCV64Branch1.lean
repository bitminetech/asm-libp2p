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

theorem topicDoneYes (e : Boundary c p s) (h : At c p s t (c.base+232)) :
    ∃ u, Segment c.base c.caller t (topicDoneEvents c) u ∧ At c p s u (c.base+104) ∧
      (view p u) = (view p t) := by
  let m58 := t
  have l58 : Live c p s m58 58 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m26 := redirect c.base 58 26 m58
  obtain ⟨h58,l26⟩ := stepJump (j:=26) e l58 2097024 rfl rfl
  have r58 : Recorded c (event c.base 58) m58 m26 := h58.recorded rfl
  refine ⟨m26,(r58 (.done _)),⟨⟨l26.stable,h.frame,h.saved⟩,l26.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m26,m58,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem nonScalarYes (e : Boundary c p s) (h : At c p s t (c.base+236))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (nonScalarEvents c) u ∧ At c p s u (c.base+104) ∧
      (view p u) = (view p t) := by
  let m59 := t
  have l59 : Live c p s m59 59 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p59_16 : m59.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m59,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run59 := (stepBranch (j:=26) (k:=60) e l59 8060
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p59_16)) rfl).1
  have test59 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test59] at run59
  let m26 := redirect c.base 59 26 m59
  obtain ⟨h59,l26⟩ := l59.taken (j:=26) e run59
  have r59 : Recorded c (event c.base 59) m59 m26 := h59.recorded rfl
  refine ⟨m26,(r59 (.done _)),⟨⟨l26.stable,h.frame,h.saved⟩,l26.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m26,m59,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem nonScalarNo (e : Boundary c p s) (h : At c p s t (c.base+236))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (nonScalarEvents c) u ∧ At c p s u (c.base+240) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m59 := t
  have l59 : Live c p s m59 59 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p59_16 : m59.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m59,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run59 := (stepBranch (j:=26) (k:=60) e l59 8060
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p59_16)) rfl).1
  have test59 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test59] at run59
  let m60 := proceed c.base 59 m59
  obtain ⟨h59,l60⟩ := l59.fall (j:=60) e rfl run59
  have r59 : Recorded c (event c.base 59) m59 m60 := h59.recorded rfl
  refine ⟨m60,(r59 (.done _)),⟨⟨l60.stable,h.frame,h.saved⟩,l60.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m60,m59,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem partialOptionYes (e : Boundary c p s) (h : At c p s t (c.base+240))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x ≠ 1#64) :
    ∃ u, Segment c.base c.caller t (partialOptionEvents c) u ∧ At c p s u (c.base+264) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m60 := t
  have l60 : Live c p s m60 60 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex60 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 60 m60) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
    rfl (put5 _ _)
  let m61 := advanceRegister c.base 60 m60 .x5 (1#64)
  obtain ⟨h60,l61⟩ := l60.writeReg (j:=61) e .x5 (1#64) rfl (by decide) rfl ex60
  have r60 : Recorded c (event c.base 60) m60 m61 := h60.recorded rfl
  have p61_15 : m61.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p61_5 : m61.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run61 := (stepBranch (j:=66) (k:=62) e l61 20
    (.Regidx 15) (.Regidx 5) .BNE (x) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p61_15)) (reg5 _ _ ((prepare_read (by decide)).trans p61_5))).1
  have test61 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (1#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test61] at run61
  let m66 := redirect c.base 61 66 m61
  obtain ⟨h61,l66⟩ := l61.taken (j:=66) e run61
  have r61 : Recorded c (event c.base 61) m61 m66 := h61.recorded rfl
  refine ⟨m66,(r60 (r61 (.done _))),⟨⟨l66.stable,h.frame,h.saved⟩,l66.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m66,m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem partialOptionNo (e : Boundary c p s) (h : At c p s t (c.base+240))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x = 1#64) :
    ∃ u, Segment c.base c.caller t (partialOptionEvents c) u ∧ At c p s u (c.base+248) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m60 := t
  have l60 : Live c p s m60 60 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex60 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 60 m60) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
    rfl (put5 _ _)
  let m61 := advanceRegister c.base 60 m60 .x5 (1#64)
  obtain ⟨h60,l61⟩ := l60.writeReg (j:=61) e .x5 (1#64) rfl (by decide) rfl ex60
  have r60 : Recorded c (event c.base 60) m60 m61 := h60.recorded rfl
  have p61_15 : m61.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p61_5 : m61.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run61 := (stepBranch (j:=66) (k:=62) e l61 20
    (.Regidx 15) (.Regidx 5) .BNE (x) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p61_15)) (reg5 _ _ ((prepare_read (by decide)).trans p61_5))).1
  have test61 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (1#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test61] at run61
  let m62 := proceed c.base 61 m61
  obtain ⟨h61,l62⟩ := l61.fall (j:=62) e rfl run61
  have r61 : Recorded c (event c.base 61) m61 m62 := h61.recorded rfl
  refine ⟨m62,(r60 (r61 (.done _))),⟨⟨l62.stable,h.frame,h.saved⟩,l62.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m62,m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


theorem cancelYes (e : Boundary c p s) (h : At c p s t (c.base+248))
    (in7 : t.regs.get? .x17 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (cancelEvents c) u ∧ At c p s u (c.base+256) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m62 := t
  have l62 : Live c p s m62 62 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p62_17 : m62.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m62,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have run62 := (stepBranch (j:=64) (k:=63) e l62 8
    (.Regidx 17) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p62_17)) rfl).1
  have test62 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test62] at run62
  let m64 := redirect c.base 62 64 m62
  obtain ⟨h62,l64⟩ := l62.taken (j:=64) e run62
  have r62 : Recorded c (event c.base 62) m62 m64 := h62.recorded rfl
  refine ⟨m64,(r62 (.done _)),⟨⟨l64.stable,h.frame,h.saved⟩,l64.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m64,m62,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]

theorem cancelNo (e : Boundary c p s) (h : At c p s t (c.base+248))
    (in7 : t.regs.get? .x17 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (cancelEvents c) u ∧ At c p s u (c.base+252) ∧
      (view p u) = (view p t) := by
  let m62 := t
  have l62 : Live c p s m62 62 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p62_17 : m62.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m62,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have run62 := (stepBranch (j:=64) (k:=63) e l62 8
    (.Regidx 17) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p62_17)) rfl).1
  have test62 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test62] at run62
  let m63 := proceed c.base 62 m62
  obtain ⟨h62,l63⟩ := l62.fall (j:=63) e rfl run62
  have r62 : Recorded c (event c.base 62) m62 m63 := h62.recorded rfl
  refine ⟨m63,(r62 (.done _)),⟨⟨l63.stable,h.frame,h.saved⟩,l63.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m63,m62,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]


theorem subDoneYes (e : Boundary c p s) (h : At c p s t (c.base+260)) :
    ∃ u, Segment c.base c.caller t (subDoneEvents c) u ∧ At c p s u (c.base+104) ∧
      (view p u) = (view p t) := by
  let m65 := t
  have l65 : Live c p s m65 65 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m26 := redirect c.base 65 26 m65
  obtain ⟨h65,l26⟩ := stepJump (j:=26) e l65 2096996 rfl rfl
  have r65 : Recorded c (event c.base 65) m65 m26 := h65.recorded rfl
  refine ⟨m26,(r65 (.done _)),⟨⟨l26.stable,h.frame,h.saved⟩,l26.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m26,m65,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.RpcSub.RISCV64
