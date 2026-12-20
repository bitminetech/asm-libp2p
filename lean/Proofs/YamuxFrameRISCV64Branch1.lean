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

theorem rejectedYes (e : Boundary c p s) (h : At c p s t (c.base+324))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x = 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (rejectedEvents c) u ∧ At c p s u (c.base+980) ∧
      (view p u) = (view p t) := by
  let m81 := t
  have l81 : Live c p s m81 81 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex81 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 81 m81) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m82 := advanceRegister c.base 81 m81 .x5 (18446744073709551615#64)
  obtain ⟨h81,l82⟩ := l81.writeReg (j:=82) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex81
  have r81 : Recorded c (event c.base 81) m81 m82 := h81.recorded rfl
  have p82_15 : m82.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m82,m81,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p82_5 : m82.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m82,m81,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run82 := (stepBranch (j:=245) (k:=83) e l82 652
    (.Regidx 15) (.Regidx 5) .BEQ (x) (18446744073709551615#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p82_15)) (reg5 _ _ ((prepare_read (by decide)).trans p82_5))).1
  have test82 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (18446744073709551615#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test82] at run82
  let m245 := redirect c.base 82 245 m82
  obtain ⟨h82,l245⟩ := l82.taken (j:=245) e run82
  have r82 : Recorded c (event c.base 82) m82 m245 := h82.recorded rfl
  refine ⟨m245,(r81 (r82 (.done _))),⟨⟨l245.stable,h.frame,h.saved⟩,l245.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m245,m82,m81,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem rejectedNo (e : Boundary c p s) (h : At c p s t (c.base+324))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x ≠ 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (rejectedEvents c) u ∧ At c p s u (c.base+332) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x15 = t.regs.get? .x15 := by
  let m81 := t
  have l81 : Live c p s m81 81 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex81 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 81 m81) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m82 := advanceRegister c.base 81 m81 .x5 (18446744073709551615#64)
  obtain ⟨h81,l82⟩ := l81.writeReg (j:=82) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex81
  have r81 : Recorded c (event c.base 81) m81 m82 := h81.recorded rfl
  have p82_15 : m82.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m82,m81,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p82_5 : m82.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m82,m81,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run82 := (stepBranch (j:=245) (k:=83) e l82 652
    (.Regidx 15) (.Regidx 5) .BEQ (x) (18446744073709551615#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p82_15)) (reg5 _ _ ((prepare_read (by decide)).trans p82_5))).1
  have test82 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (18446744073709551615#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test82] at run82
  let m83 := proceed c.base 82 m82
  obtain ⟨h82,l83⟩ := l82.fall (j:=83) e rfl run82
  have r82 : Recorded c (event c.base 82) m82 m83 := h82.recorded rfl
  refine ⟨m83,(r81 (r82 (.done _))),⟨⟨l83.stable,h.frame,h.saved⟩,l83.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m83,m82,m81,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


theorem absentYes (e : Boundary c p s) (h : At c p s t (c.base+352))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (absentEvents c) u ∧ At c p s u (c.base+796) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m88 := t
  have l88 : Live c p s m88 88 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p88_15 : m88.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m88,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run88 := (stepBranch (j:=199) (k:=89) e l88 444
    (.Regidx 15) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p88_15)) rfl).1
  have test88 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test88] at run88
  let m199 := redirect c.base 88 199 m88
  obtain ⟨h88,l199⟩ := l88.taken (j:=199) e run88
  have r88 : Recorded c (event c.base 88) m88 m199 := h88.recorded rfl
  refine ⟨m199,(r88 (.done _)),⟨⟨l199.stable,h.frame,h.saved⟩,l199.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m199,m88,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem absentNo (e : Boundary c p s) (h : At c p s t (c.base+352))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (absentEvents c) u ∧ At c p s u (c.base+356) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 := by
  let m88 := t
  have l88 : Live c p s m88 88 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p88_15 : m88.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m88,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run88 := (stepBranch (j:=199) (k:=89) e l88 444
    (.Regidx 15) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p88_15)) rfl).1
  have test88 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test88] at run88
  let m89 := proceed c.base 88 m88
  obtain ⟨h88,l89⟩ := l88.fall (j:=89) e rfl run88
  have r88 : Recorded c (event c.base 88) m88 m89 := h88.recorded rfl
  refine ⟨m89,(r88 (.done _)),⟨⟨l89.stable,h.frame,h.saved⟩,l89.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m89,m88,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


theorem windowYes (e : Boundary c p s) (h : At c p s t (c.base+404))
    (in7 : t.regs.get? .x17 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (windowEvents c) u ∧ At c p s u (c.base+432) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x13 = t.regs.get? .x13 ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m101 := t
  have l101 : Live c p s m101 101 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p101_17 : m101.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m101,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have run101 := (stepBranch (j:=108) (k:=102) e l101 28
    (.Regidx 17) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p101_17)) rfl).1
  have test101 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test101] at run101
  let m108 := redirect c.base 101 108 m101
  obtain ⟨h101,l108⟩ := l101.taken (j:=108) e run101
  have r101 : Recorded c (event c.base 101) m101 m108 := h101.recorded rfl
  refine ⟨m108,(r101 (.done _)),⟨⟨l108.stable,h.frame,h.saved⟩,l108.pc,?_⟩,rfl,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m108,m101,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]

theorem windowNo (e : Boundary c p s) (h : At c p s t (c.base+404))
    (in7 : t.regs.get? .x17 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (windowEvents c) u ∧ At c p s u (c.base+408) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x13 = t.regs.get? .x13 ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m101 := t
  have l101 : Live c p s m101 101 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p101_17 : m101.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m101,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have run101 := (stepBranch (j:=108) (k:=102) e l101 28
    (.Regidx 17) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p101_17)) rfl).1
  have test101 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test101] at run101
  let m102 := proceed c.base 101 m101
  obtain ⟨h101,l102⟩ := l101.fall (j:=102) e rfl run101
  have r101 : Recorded c (event c.base 101) m101 m102 := h101.recorded rfl
  refine ⟨m102,(r101 (.done _)),⟨⟨l102.stable,h.frame,h.saved⟩,l102.pc,?_⟩,rfl,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m102,m101,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]


end Libp2p.YamuxFrame.RISCV64
