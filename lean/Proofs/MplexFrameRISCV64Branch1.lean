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

theorem existingYes (e : Boundary c p s) (h : At c p s t (c.base+160))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (existingEvents c) u ∧ At c p s u (c.base+252) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m40 := t
  have l40 : Live c p s m40 40 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p40_15 : m40.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m40,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run40 := (stepBranch (j:=63) (k:=41) e l40 92
    (.Regidx 15) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p40_15)) rfl).1
  have test40 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test40] at run40
  let m63 := redirect c.base 40 63 m40
  obtain ⟨h40,l63⟩ := l40.taken (j:=63) e run40
  have r40 : Recorded c (event c.base 40) m40 m63 := h40.recorded rfl
  refine ⟨m63,(r40 (.done _)),⟨⟨l63.stable,h.frame,h.saved⟩,l63.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m63,m40,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem existingNo (e : Boundary c p s) (h : At c p s t (c.base+160))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (existingEvents c) u ∧ At c p s u (c.base+164) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m40 := t
  have l40 : Live c p s m40 40 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p40_15 : m40.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m40,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run40 := (stepBranch (j:=63) (k:=41) e l40 92
    (.Regidx 15) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p40_15)) rfl).1
  have test40 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test40] at run40
  let m41 := proceed c.base 40 m40
  obtain ⟨h40,l41⟩ := l40.fall (j:=41) e rfl run40
  have r40 : Recorded c (event c.base 40) m40 m41 := h40.recorded rfl
  refine ⟨m41,(r40 (.done _)),⟨⟨l41.stable,h.frame,h.saved⟩,l41.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m41,m40,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


theorem duplicateYes (e : Boundary c p s) (h : At c p s t (c.base+164))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (duplicateEvents c) u ∧ At c p s u (c.base+716) ∧
      (view p u) = (view p t) := by
  let m41 := t
  have l41 : Live c p s m41 41 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p41_14 : m41.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m41,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run41 := (stepBranch (j:=179) (k:=42) e l41 552
    (.Regidx 14) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p41_14)) rfl).1
  have test41 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test41] at run41
  let m179 := redirect c.base 41 179 m41
  obtain ⟨h41,l179⟩ := l41.taken (j:=179) e run41
  have r41 : Recorded c (event c.base 41) m41 m179 := h41.recorded rfl
  refine ⟨m179,(r41 (.done _)),⟨⟨l179.stable,h.frame,h.saved⟩,l179.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m179,m41,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]

theorem duplicateNo (e : Boundary c p s) (h : At c p s t (c.base+164))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (duplicateEvents c) u ∧ At c p s u (c.base+168) ∧
      (view p u) = (view p t) := by
  let m41 := t
  have l41 : Live c p s m41 41 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p41_14 : m41.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m41,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run41 := (stepBranch (j:=179) (k:=42) e l41 552
    (.Regidx 14) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p41_14)) rfl).1
  have test41 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test41] at run41
  let m42 := proceed c.base 41 m41
  obtain ⟨h41,l42⟩ := l41.fall (j:=42) e rfl run41
  have r41 : Recorded c (event c.base 41) m41 m42 := h41.recorded rfl
  refine ⟨m42,(r41 (.done _)),⟨⟨l42.stable,h.frame,h.saved⟩,l42.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m42,m41,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem createdYes (e : Boundary c p s) (h : At c p s t (c.base+196))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (createdEvents c) u ∧ At c p s u (c.base+736) ∧
      (view p u) = (view p t) := by
  let m49 := t
  have l49 : Live c p s m49 49 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p49_14 : m49.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m49,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run49 := (stepBranch (j:=184) (k:=50) e l49 540
    (.Regidx 14) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p49_14)) rfl).1
  have test49 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test49] at run49
  let m184 := redirect c.base 49 184 m49
  obtain ⟨h49,l184⟩ := l49.taken (j:=184) e run49
  have r49 : Recorded c (event c.base 49) m49 m184 := h49.recorded rfl
  refine ⟨m184,(r49 (.done _)),⟨⟨l184.stable,h.frame,h.saved⟩,l184.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m184,m49,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]

theorem createdNo (e : Boundary c p s) (h : At c p s t (c.base+196))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (createdEvents c) u ∧ At c p s u (c.base+200) ∧
      (view p u) = (view p t) := by
  let m49 := t
  have l49 : Live c p s m49 49 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p49_14 : m49.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m49,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run49 := (stepBranch (j:=184) (k:=50) e l49 540
    (.Regidx 14) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p49_14)) rfl).1
  have test49 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test49] at run49
  let m50 := proceed c.base 49 m49
  obtain ⟨h49,l50⟩ := l49.fall (j:=50) e rfl run49
  have r49 : Recorded c (event c.base 49) m49 m50 := h49.recorded rfl
  refine ⟨m50,(r49 (.done _)),⟨⟨l50.stable,h.frame,h.saved⟩,l50.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m50,m49,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem afterResetYes (e : Boundary c p s) (h : At c p s t (c.base+248)) :
    ∃ u, Segment c.base c.caller t (afterResetEvents c) u ∧ At c p s u (c.base+736) ∧
      (view p u) = (view p t) := by
  let m62 := t
  have l62 : Live c p s m62 62 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m184 := redirect c.base 62 184 m62
  obtain ⟨h62,l184⟩ := stepJump (j:=184) e l62 488 rfl rfl
  have r62 : Recorded c (event c.base 62) m62 m184 := h62.recorded rfl
  refine ⟨m184,(r62 (.done _)),⟨⟨l184.stable,h.frame,h.saved⟩,l184.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m184,m62,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem missingYes (e : Boundary c p s) (h : At c p s t (c.base+252))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (missingEvents c) u ∧ At c p s u (c.base+736) ∧
      (view p u) = (view p t) := by
  let m63 := t
  have l63 : Live c p s m63 63 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p63_14 : m63.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m63,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run63 := (stepBranch (j:=184) (k:=64) e l63 484
    (.Regidx 14) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p63_14)) rfl).1
  have test63 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test63] at run63
  let m184 := redirect c.base 63 184 m63
  obtain ⟨h63,l184⟩ := l63.taken (j:=184) e run63
  have r63 : Recorded c (event c.base 63) m63 m184 := h63.recorded rfl
  refine ⟨m184,(r63 (.done _)),⟨⟨l184.stable,h.frame,h.saved⟩,l184.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m184,m63,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]

theorem missingNo (e : Boundary c p s) (h : At c p s t (c.base+252))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (missingEvents c) u ∧ At c p s u (c.base+256) ∧
      (view p u) = (view p t) := by
  let m63 := t
  have l63 : Live c p s m63 63 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p63_14 : m63.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m63,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run63 := (stepBranch (j:=184) (k:=64) e l63 484
    (.Regidx 14) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p63_14)) rfl).1
  have test63 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test63] at run63
  let m64 := proceed c.base 63 m63
  obtain ⟨h63,l64⟩ := l63.fall (j:=64) e rfl run63
  have r63 : Recorded c (event c.base 63) m63 m64 := h63.recorded rfl
  refine ⟨m64,(r63 (.done _)),⟨⟨l64.stable,h.frame,h.saved⟩,l64.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m64,m63,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


end Libp2p.MplexFrame.RISCV64
