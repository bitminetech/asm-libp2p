import Models.RpcPartialRISCV64Events
import Proofs.RpcPartialRISCV64Scratch
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem disabledYes (e : Boundary c p s) (h : At c p s t (c.base+28))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (disabledEvents c) u ∧ At c p s u (c.base+752) ∧
      (view p u) = (view p t) := by
  let m7 := t
  have l7 : Live c p s m7 7 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p7_14 : m7.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m7,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run7 := (stepBranch (j:=188) (k:=8) e l7 724
    (.Regidx 14) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p7_14)) rfl).1
  have test7 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test7] at run7
  let m188 := redirect c.base 7 188 m7
  obtain ⟨h7,l188⟩ := l7.taken (j:=188) e run7
  have r7 : Recorded c (event c.base 7) m7 m188 := h7.recorded rfl
  refine ⟨m188,(r7 (.done _)),⟨⟨l188.stable,h.frame,h.saved⟩,l188.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m188,m7,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]

theorem disabledNo (e : Boundary c p s) (h : At c p s t (c.base+28))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (disabledEvents c) u ∧ At c p s u (c.base+32) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x11 = t.regs.get? .x11 := by
  let m7 := t
  have l7 : Live c p s m7 7 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p7_14 : m7.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m7,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run7 := (stepBranch (j:=188) (k:=8) e l7 724
    (.Regidx 14) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p7_14)) rfl).1
  have test7 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test7] at run7
  let m8 := proceed c.base 7 m7
  obtain ⟨h7,l8⟩ := l7.fall (j:=8) e rfl run7
  have r7 : Recorded c (event c.base 7) m7 m8 := h7.recorded rfl
  refine ⟨m8,(r7 (.done _)),⟨⟨l8.stable,h.frame,h.saved⟩,l8.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m8,m7,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem unsupportedYes (e : Boundary c p s) (h : At c p s t (c.base+68))
    (in7 : t.regs.get? .x17 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (unsupportedEvents c) u ∧ At c p s u (c.base+752) ∧
      (view p u) = (view p t) := by
  let m17 := t
  have l17 : Live c p s m17 17 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p17_17 : m17.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m17,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have run17 := (stepBranch (j:=188) (k:=18) e l17 684
    (.Regidx 17) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p17_17)) rfl).1
  have test17 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test17] at run17
  let m188 := redirect c.base 17 188 m17
  obtain ⟨h17,l188⟩ := l17.taken (j:=188) e run17
  have r17 : Recorded c (event c.base 17) m17 m188 := h17.recorded rfl
  refine ⟨m188,(r17 (.done _)),⟨⟨l188.stable,h.frame,h.saved⟩,l188.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m188,m17,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]

theorem unsupportedNo (e : Boundary c p s) (h : At c p s t (c.base+68))
    (in7 : t.regs.get? .x17 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (unsupportedEvents c) u ∧ At c p s u (c.base+72) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x11 = t.regs.get? .x11 ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 := by
  let m17 := t
  have l17 : Live c p s m17 17 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p17_17 : m17.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m17,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have run17 := (stepBranch (j:=188) (k:=18) e l17 684
    (.Regidx 17) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p17_17)) rfl).1
  have test17 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test17] at run17
  let m18 := proceed c.base 17 m17
  obtain ⟨h17,l18⟩ := l17.fall (j:=18) e rfl run17
  have r17 : Recorded c (event c.base 17) m17 m18 := h17.recorded rfl
  refine ⟨m18,(r17 (.done _)),⟨⟨l18.stable,h.frame,h.saved⟩,l18.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m18,m17,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]


theorem parsedYes (e : Boundary c p s) (h : At c p s t (c.base+188))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (parsedEvents c) u ∧ At c p s u (c.base+336) ∧
      (view p u) = (view p t) := by
  let m47 := t
  have l47 : Live c p s m47 47 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p47_14 : m47.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m47,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run47 := (stepBranch (j:=84) (k:=48) e l47 148
    (.Regidx 14) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p47_14)) rfl).1
  have test47 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test47] at run47
  let m84 := redirect c.base 47 84 m47
  obtain ⟨h47,l84⟩ := l47.taken (j:=84) e run47
  have r47 : Recorded c (event c.base 47) m47 m84 := h47.recorded rfl
  refine ⟨m84,(r47 (.done _)),⟨⟨l84.stable,h.frame,h.saved⟩,l84.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m84,m47,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]

theorem parsedNo (e : Boundary c p s) (h : At c p s t (c.base+188))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (parsedEvents c) u ∧ At c p s u (c.base+192) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m47 := t
  have l47 : Live c p s m47 47 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p47_14 : m47.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m47,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run47 := (stepBranch (j:=84) (k:=48) e l47 148
    (.Regidx 14) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p47_14)) rfl).1
  have test47 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test47] at run47
  let m48 := proceed c.base 47 m47
  obtain ⟨h47,l48⟩ := l47.fall (j:=48) e rfl run47
  have r47 : Recorded c (event c.base 47) m47 m48 := h47.recorded rfl
  refine ⟨m48,(r47 (.done _)),⟨⟨l48.stable,h.frame,h.saved⟩,l48.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m48,m47,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem malformedYes (e : Boundary c p s) (h : At c p s t (c.base+192))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x ≠ 1#64) :
    ∃ u, Segment c.base c.caller t (malformedEvents c) u ∧ At c p s u (c.base+752) ∧
      (view p u) = (view p t) := by
  let m48 := t
  have l48 : Live c p s m48 48 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex48 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 48 m48) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
    rfl (put5 _ _)
  let m49 := advanceRegister c.base 48 m48 .x5 (1#64)
  obtain ⟨h48,l49⟩ := l48.writeReg (j:=49) e .x5 (1#64) rfl (by decide) rfl ex48
  have r48 : Recorded c (event c.base 48) m48 m49 := h48.recorded rfl
  have p49_14 : m49.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m49,m48,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have p49_5 : m49.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m49,m48,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run49 := (stepBranch (j:=188) (k:=50) e l49 556
    (.Regidx 14) (.Regidx 5) .BNE (x) (1#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p49_14)) (reg5 _ _ ((prepare_read (by decide)).trans p49_5))).1
  have test49 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (1#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test49] at run49
  let m188 := redirect c.base 49 188 m49
  obtain ⟨h49,l188⟩ := l49.taken (j:=188) e run49
  have r49 : Recorded c (event c.base 49) m49 m188 := h49.recorded rfl
  refine ⟨m188,(r48 (r49 (.done _))),⟨⟨l188.stable,h.frame,h.saved⟩,l188.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m188,m49,m48,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]

theorem malformedNo (e : Boundary c p s) (h : At c p s t (c.base+192))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x = 1#64) :
    ∃ u, Segment c.base c.caller t (malformedEvents c) u ∧ At c p s u (c.base+200) ∧
      (view p u) = (view p t) := by
  let m48 := t
  have l48 : Live c p s m48 48 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex48 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 48 m48) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
    rfl (put5 _ _)
  let m49 := advanceRegister c.base 48 m48 .x5 (1#64)
  obtain ⟨h48,l49⟩ := l48.writeReg (j:=49) e .x5 (1#64) rfl (by decide) rfl ex48
  have r48 : Recorded c (event c.base 48) m48 m49 := h48.recorded rfl
  have p49_14 : m49.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m49,m48,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have p49_5 : m49.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m49,m48,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run49 := (stepBranch (j:=188) (k:=50) e l49 556
    (.Regidx 14) (.Regidx 5) .BNE (x) (1#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p49_14)) (reg5 _ _ ((prepare_read (by decide)).trans p49_5))).1
  have test49 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (1#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test49] at run49
  let m50 := proceed c.base 49 m49
  obtain ⟨h49,l50⟩ := l49.fall (j:=50) e rfl run49
  have r49 : Recorded c (event c.base 49) m49 m50 := h49.recorded rfl
  refine ⟨m50,(r48 (r49 (.done _))),⟨⟨l50.stable,h.frame,h.saved⟩,l50.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m50,m49,m48,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


end Libp2p.RpcPartial.RISCV64
