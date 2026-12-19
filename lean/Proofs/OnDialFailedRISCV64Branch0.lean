import Models.OnDialFailedRISCV64Events
import Proofs.OnDialFailedRISCV64Scratch
noncomputable section

namespace Libp2p.OnDialFailed.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem missYes (e : Boundary c p s) (h : At c p s t (c.base+32))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (missEvents c) u ∧ At c p s u (c.base+116) ∧
      (view p u) = (view p t) := by
  let m8 := t
  have l8 : Live c p s m8 8 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p8_14 : m8.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m8,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run8 := (stepBranch (j:=29) (k:=9) e l8 84
    (.Regidx 14) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p8_14)) rfl).1
  have test8 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test8] at run8
  let m29 := redirect c.base 8 29 m8
  obtain ⟨h8,l29⟩ := l8.taken (j:=29) e run8
  have r8 : Recorded c (event c.base 8) m8 m29 := h8.recorded rfl
  refine ⟨m29,(r8 (.done _)),⟨⟨l29.stable,h.frame,h.saved⟩,l29.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m29,m8,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]

theorem missNo (e : Boundary c p s) (h : At c p s t (c.base+32))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (missEvents c) u ∧ At c p s u (c.base+36) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m8 := t
  have l8 : Live c p s m8 8 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p8_14 : m8.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m8,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run8 := (stepBranch (j:=29) (k:=9) e l8 84
    (.Regidx 14) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p8_14)) rfl).1
  have test8 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test8] at run8
  let m9 := proceed c.base 8 m8
  obtain ⟨h8,l9⟩ := l8.fall (j:=9) e rfl run8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  refine ⟨m9,(r8 (.done _)),⟨⟨l9.stable,h.frame,h.saved⟩,l9.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m9,m8,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem transportYes (e : Boundary c p s) (h : At c p s t (c.base+52))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (transportEvents c) u ∧ At c p s u (c.base+116) ∧
      (view p u) = (view p t) := by
  let m13 := t
  have l13 : Live c p s m13 13 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p13_16 : m13.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run13 := (stepBranch (j:=29) (k:=14) e l13 64
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p13_16)) rfl).1
  have test13 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test13] at run13
  let m29 := redirect c.base 13 29 m13
  obtain ⟨h13,l29⟩ := l13.taken (j:=29) e run13
  have r13 : Recorded c (event c.base 13) m13 m29 := h13.recorded rfl
  refine ⟨m29,(r13 (.done _)),⟨⟨l29.stable,h.frame,h.saved⟩,l29.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m29,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem transportNo (e : Boundary c p s) (h : At c p s t (c.base+52))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (transportEvents c) u ∧ At c p s u (c.base+56) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m13 := t
  have l13 : Live c p s m13 13 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p13_16 : m13.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run13 := (stepBranch (j:=29) (k:=14) e l13 64
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p13_16)) rfl).1
  have test13 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test13] at run13
  let m14 := proceed c.base 13 m13
  obtain ⟨h13,l14⟩ := l13.fall (j:=14) e rfl run13
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  refine ⟨m14,(r13 (.done _)),⟨⟨l14.stable,h.frame,h.saved⟩,l14.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem closingYes (e : Boundary c p s) (h : At c p s t (c.base+64))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x = 7#64) :
    ∃ u, Segment c.base c.caller t (closingEvents c) u ∧ At c p s u (c.base+104) ∧
      (view p u) = (view p t) := by
  let m16 := t
  have l16 : Live c p s m16 16 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex16 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 16 m16) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 7
    rfl (put5 _ _)
  let m17 := advanceRegister c.base 16 m16 .x5 (7#64)
  obtain ⟨h16,l17⟩ := l16.writeReg (j:=17) e .x5 (7#64) rfl (by decide) rfl ex16
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  have p17_15 : m17.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m17,m16,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p17_5 : m17.regs.get? .x5 = some (7#64) := by
    simp (disch := decide) only [m17,m16,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run17 := (stepBranch (j:=26) (k:=18) e l17 36
    (.Regidx 15) (.Regidx 5) .BEQ (x) (7#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p17_15)) (reg5 _ _ ((prepare_read (by decide)).trans p17_5))).1
  have test17 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (7#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test17] at run17
  let m26 := redirect c.base 17 26 m17
  obtain ⟨h17,l26⟩ := l17.taken (j:=26) e run17
  have r17 : Recorded c (event c.base 17) m17 m26 := h17.recorded rfl
  refine ⟨m26,(r16 (r17 (.done _))),⟨⟨l26.stable,h.frame,h.saved⟩,l26.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m26,m17,m16,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem closingNo (e : Boundary c p s) (h : At c p s t (c.base+64))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x ≠ 7#64) :
    ∃ u, Segment c.base c.caller t (closingEvents c) u ∧ At c p s u (c.base+72) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x15 = t.regs.get? .x15 := by
  let m16 := t
  have l16 : Live c p s m16 16 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex16 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 16 m16) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 7
    rfl (put5 _ _)
  let m17 := advanceRegister c.base 16 m16 .x5 (7#64)
  obtain ⟨h16,l17⟩ := l16.writeReg (j:=17) e .x5 (7#64) rfl (by decide) rfl ex16
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  have p17_15 : m17.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m17,m16,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p17_5 : m17.regs.get? .x5 = some (7#64) := by
    simp (disch := decide) only [m17,m16,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run17 := (stepBranch (j:=26) (k:=18) e l17 36
    (.Regidx 15) (.Regidx 5) .BEQ (x) (7#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p17_15)) (reg5 _ _ ((prepare_read (by decide)).trans p17_5))).1
  have test17 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (7#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test17] at run17
  let m18 := proceed c.base 17 m17
  obtain ⟨h17,l18⟩ := l17.fall (j:=18) e rfl run17
  have r17 : Recorded c (event c.base 17) m17 m18 := h17.recorded rfl
  refine ⟨m18,(r16 (r17 (.done _))),⟨⟨l18.stable,h.frame,h.saved⟩,l18.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m18,m17,m16,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


theorem inactiveYes (e : Boundary c p s) (h : At c p s t (c.base+72))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x ≠ 1#64) :
    ∃ u, Segment c.base c.caller t (inactiveEvents c) u ∧ At c p s u (c.base+116) ∧
      (view p u) = (view p t) := by
  let m18 := t
  have l18 : Live c p s m18 18 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex18 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 18 m18) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
    rfl (put5 _ _)
  let m19 := advanceRegister c.base 18 m18 .x5 (1#64)
  obtain ⟨h18,l19⟩ := l18.writeReg (j:=19) e .x5 (1#64) rfl (by decide) rfl ex18
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  have p19_15 : m19.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p19_5 : m19.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run19 := (stepBranch (j:=29) (k:=20) e l19 40
    (.Regidx 15) (.Regidx 5) .BNE (x) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p19_15)) (reg5 _ _ ((prepare_read (by decide)).trans p19_5))).1
  have test19 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (1#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test19] at run19
  let m29 := redirect c.base 19 29 m19
  obtain ⟨h19,l29⟩ := l19.taken (j:=29) e run19
  have r19 : Recorded c (event c.base 19) m19 m29 := h19.recorded rfl
  refine ⟨m29,(r18 (r19 (.done _))),⟨⟨l29.stable,h.frame,h.saved⟩,l29.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m29,m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem inactiveNo (e : Boundary c p s) (h : At c p s t (c.base+72))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x = 1#64) :
    ∃ u, Segment c.base c.caller t (inactiveEvents c) u ∧ At c p s u (c.base+80) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 := by
  let m18 := t
  have l18 : Live c p s m18 18 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex18 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 18 m18) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
    rfl (put5 _ _)
  let m19 := advanceRegister c.base 18 m18 .x5 (1#64)
  obtain ⟨h18,l19⟩ := l18.writeReg (j:=19) e .x5 (1#64) rfl (by decide) rfl ex18
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  have p19_15 : m19.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p19_5 : m19.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run19 := (stepBranch (j:=29) (k:=20) e l19 40
    (.Regidx 15) (.Regidx 5) .BNE (x) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p19_15)) (reg5 _ _ ((prepare_read (by decide)).trans p19_5))).1
  have test19 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (1#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test19] at run19
  let m20 := proceed c.base 19 m19
  obtain ⟨h19,l20⟩ := l19.fall (j:=20) e rfl run19
  have r19 : Recorded c (event c.base 19) m19 m20 := h19.recorded rfl
  refine ⟨m20,(r18 (r19 (.done _))),⟨⟨l20.stable,h.frame,h.saved⟩,l20.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m20,m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


end Libp2p.OnDialFailed.RISCV64
