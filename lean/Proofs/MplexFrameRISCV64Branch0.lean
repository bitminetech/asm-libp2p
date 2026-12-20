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

theorem tooLongYes (e : Boundary c p s) (h : At c p s t (c.base+48))
    (in5 : t.regs.get? .x15 = some (x))
    (in6 : t.regs.get? .x16 = some (y)) (ok : y ≤ x) :
    ∃ u, Segment c.base c.caller t (tooLongEvents c) u ∧ At c p s u (c.base+716) ∧
      (view p u) = (view p t) := by
  let m12 := t
  have l12 : Live c p s m12 12 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p12_15 : m12.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m12,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,in6,show (7:Word) = 7#64 from rfl]
  have p12_16 : m12.regs.get? .x16 = some (y) := by
    simp (disch := decide) only [m12,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,in6,show (7:Word) = 7#64 from rfl]
  have run12 := (stepBranch (j:=179) (k:=13) e l12 668
    (.Regidx 15) (.Regidx 16) .BGEU (x) (y) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p12_15)) (reg16 _ _ ((prepare_read (by decide)).trans p12_16))).1
  have test12 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (y) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test12] at run12
  let m179 := redirect c.base 12 179 m12
  obtain ⟨h12,l179⟩ := l12.taken (j:=179) e run12
  have r12 : Recorded c (event c.base 12) m12 m179 := h12.recorded rfl
  refine ⟨m179,(r12 (.done _)),⟨⟨l179.stable,h.frame,h.saved⟩,l179.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m179,m12,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,in6]

theorem tooLongNo (e : Boundary c p s) (h : At c p s t (c.base+48))
    (in5 : t.regs.get? .x15 = some (x))
    (in6 : t.regs.get? .x16 = some (y)) (ok : x < y) :
    ∃ u, Segment c.base c.caller t (tooLongEvents c) u ∧ At c p s u (c.base+52) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x11 = t.regs.get? .x11 ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 := by
  let m12 := t
  have l12 : Live c p s m12 12 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p12_15 : m12.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m12,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,in6,show (7:Word) = 7#64 from rfl]
  have p12_16 : m12.regs.get? .x16 = some (y) := by
    simp (disch := decide) only [m12,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,in6,show (7:Word) = 7#64 from rfl]
  have run12 := (stepBranch (j:=179) (k:=13) e l12 668
    (.Regidx 15) (.Regidx 16) .BGEU (x) (y) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p12_15)) (reg16 _ _ ((prepare_read (by decide)).trans p12_16))).1
  have test12 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (y) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test12] at run12
  let m13 := proceed c.base 12 m12
  obtain ⟨h12,l13⟩ := l12.fall (j:=13) e rfl run12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  refine ⟨m13,(r12 (.done _)),⟨⟨l13.stable,h.frame,h.saved⟩,l13.pc,?_⟩,rfl,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m13,m12,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,in6]


theorem badIDYes (e : Boundary c p s) (h : At c p s t (c.base+60))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (badIDEvents c) u ∧ At c p s u (c.base+716) ∧
      (view p u) = (view p t) := by
  let m15 := t
  have l15 : Live c p s m15 15 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p15_16 : m15.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m15,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run15 := (stepBranch (j:=179) (k:=16) e l15 656
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p15_16)) rfl).1
  have test15 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test15] at run15
  let m179 := redirect c.base 15 179 m15
  obtain ⟨h15,l179⟩ := l15.taken (j:=179) e run15
  have r15 : Recorded c (event c.base 15) m15 m179 := h15.recorded rfl
  refine ⟨m179,(r15 (.done _)),⟨⟨l179.stable,h.frame,h.saved⟩,l179.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m179,m15,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem badIDNo (e : Boundary c p s) (h : At c p s t (c.base+60))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (badIDEvents c) u ∧ At c p s u (c.base+64) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x11 = t.regs.get? .x11 ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 := by
  let m15 := t
  have l15 : Live c p s m15 15 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p15_16 : m15.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m15,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run15 := (stepBranch (j:=179) (k:=16) e l15 656
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p15_16)) rfl).1
  have test15 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test15] at run15
  let m16 := proceed c.base 15 m15
  obtain ⟨h15,l16⟩ := l15.fall (j:=16) e rfl run15
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  refine ⟨m16,(r15 (.done _)),⟨⟨l16.stable,h.frame,h.saved⟩,l16.pc,?_⟩,rfl,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m16,m15,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem reservedYes (e : Boundary c p s) (h : At c p s t (c.base+72))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 7#64) :
    ∃ u, Segment c.base c.caller t (reservedEvents c) u ∧ At c p s u (c.base+716) ∧
      (view p u) = (view p t) := by
  let m18 := t
  have l18 : Live c p s m18 18 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex18 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 18 m18) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 7
    rfl (put5 _ _)
  let m19 := advanceRegister c.base 18 m18 .x5 (7#64)
  obtain ⟨h18,l19⟩ := l18.writeReg (j:=19) e .x5 (7#64) rfl (by decide) rfl ex18
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  have p19_16 : m19.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p19_5 : m19.regs.get? .x5 = some (7#64) := by
    simp (disch := decide) only [m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run19 := (stepBranch (j:=179) (k:=20) e l19 640
    (.Regidx 16) (.Regidx 5) .BEQ (x) (7#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p19_16)) (reg5 _ _ ((prepare_read (by decide)).trans p19_5))).1
  have test19 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (7#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test19] at run19
  let m179 := redirect c.base 19 179 m19
  obtain ⟨h19,l179⟩ := l19.taken (j:=179) e run19
  have r19 : Recorded c (event c.base 19) m19 m179 := h19.recorded rfl
  refine ⟨m179,(r18 (r19 (.done _))),⟨⟨l179.stable,h.frame,h.saved⟩,l179.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m179,m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem reservedNo (e : Boundary c p s) (h : At c p s t (c.base+72))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 7#64) :
    ∃ u, Segment c.base c.caller t (reservedEvents c) u ∧ At c p s u (c.base+80) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x11 = t.regs.get? .x11 ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m18 := t
  have l18 : Live c p s m18 18 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex18 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 18 m18) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 7
    rfl (put5 _ _)
  let m19 := advanceRegister c.base 18 m18 .x5 (7#64)
  obtain ⟨h18,l19⟩ := l18.writeReg (j:=19) e .x5 (7#64) rfl (by decide) rfl ex18
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  have p19_16 : m19.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p19_5 : m19.regs.get? .x5 = some (7#64) := by
    simp (disch := decide) only [m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run19 := (stepBranch (j:=179) (k:=20) e l19 640
    (.Regidx 16) (.Regidx 5) .BEQ (x) (7#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p19_16)) (reg5 _ _ ((prepare_read (by decide)).trans p19_5))).1
  have test19 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (7#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test19] at run19
  let m20 := proceed c.base 19 m19
  obtain ⟨h19,l20⟩ := l19.fall (j:=20) e rfl run19
  have r19 : Recorded c (event c.base 19) m19 m20 := h19.recorded rfl
  refine ⟨m20,(r18 (r19 (.done _))),⟨⟨l20.stable,h.frame,h.saved⟩,l20.pc,?_⟩,rfl,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m20,m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


end Libp2p.MplexFrame.RISCV64
