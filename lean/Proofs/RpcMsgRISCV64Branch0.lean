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

theorem parsedYes (e : Boundary c p s) (h : At c p s t (c.base+152))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (parsedEvents c) u ∧ At c p s u (c.base+296) ∧
      (view p u) = (view p t) := by
  let m38 := t
  have l38 : Live c p s m38 38 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p38_14 : m38.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m38,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run38 := (stepBranch (j:=74) (k:=39) e l38 144
    (.Regidx 14) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p38_14)) rfl).1
  have test38 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test38] at run38
  let m74 := redirect c.base 38 74 m38
  obtain ⟨h38,l74⟩ := l38.taken (j:=74) e run38
  have r38 : Recorded c (event c.base 38) m38 m74 := h38.recorded rfl
  refine ⟨m74,(r38 (.done _)),⟨⟨l74.stable,h.frame,h.saved⟩,l74.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m74,m38,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]

theorem parsedNo (e : Boundary c p s) (h : At c p s t (c.base+152))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (parsedEvents c) u ∧ At c p s u (c.base+156) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m38 := t
  have l38 : Live c p s m38 38 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p38_14 : m38.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m38,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run38 := (stepBranch (j:=74) (k:=39) e l38 144
    (.Regidx 14) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p38_14)) rfl).1
  have test38 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test38] at run38
  let m39 := proceed c.base 38 m38
  obtain ⟨h38,l39⟩ := l38.fall (j:=39) e rfl run38
  have r38 : Recorded c (event c.base 38) m38 m39 := h38.recorded rfl
  refine ⟨m39,(r38 (.done _)),⟨⟨l39.stable,h.frame,h.saved⟩,l39.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m39,m38,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem malformedYes (e : Boundary c p s) (h : At c p s t (c.base+156))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x ≠ 1#64) :
    ∃ u, Segment c.base c.caller t (malformedEvents c) u ∧ At c p s u (c.base+992) ∧
      (view p u) = (view p t) := by
  let m39 := t
  have l39 : Live c p s m39 39 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex39 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 39 m39) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
    rfl (put5 _ _)
  let m40 := advanceRegister c.base 39 m39 .x5 (1#64)
  obtain ⟨h39,l40⟩ := l39.writeReg (j:=40) e .x5 (1#64) rfl (by decide) rfl ex39
  have r39 : Recorded c (event c.base 39) m39 m40 := h39.recorded rfl
  have p40_14 : m40.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m40,m39,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have p40_5 : m40.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m40,m39,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run40 := (stepBranch (j:=248) (k:=41) e l40 832
    (.Regidx 14) (.Regidx 5) .BNE (x) (1#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p40_14)) (reg5 _ _ ((prepare_read (by decide)).trans p40_5))).1
  have test40 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (1#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test40] at run40
  let m248 := redirect c.base 40 248 m40
  obtain ⟨h40,l248⟩ := l40.taken (j:=248) e run40
  have r40 : Recorded c (event c.base 40) m40 m248 := h40.recorded rfl
  refine ⟨m248,(r39 (r40 (.done _))),⟨⟨l248.stable,h.frame,h.saved⟩,l248.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m248,m40,m39,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]

theorem malformedNo (e : Boundary c p s) (h : At c p s t (c.base+156))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x = 1#64) :
    ∃ u, Segment c.base c.caller t (malformedEvents c) u ∧ At c p s u (c.base+164) ∧
      (view p u) = (view p t) := by
  let m39 := t
  have l39 : Live c p s m39 39 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex39 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 39 m39) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
    rfl (put5 _ _)
  let m40 := advanceRegister c.base 39 m39 .x5 (1#64)
  obtain ⟨h39,l40⟩ := l39.writeReg (j:=40) e .x5 (1#64) rfl (by decide) rfl ex39
  have r39 : Recorded c (event c.base 39) m39 m40 := h39.recorded rfl
  have p40_14 : m40.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m40,m39,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have p40_5 : m40.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m40,m39,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run40 := (stepBranch (j:=248) (k:=41) e l40 832
    (.Regidx 14) (.Regidx 5) .BNE (x) (1#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p40_14)) (reg5 _ _ ((prepare_read (by decide)).trans p40_5))).1
  have test40 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (1#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test40] at run40
  let m41 := proceed c.base 40 m40
  obtain ⟨h40,l41⟩ := l40.fall (j:=41) e rfl run40
  have r40 : Recorded c (event c.base 40) m40 m41 := h40.recorded rfl
  refine ⟨m41,(r39 (r40 (.done _))),⟨⟨l41.stable,h.frame,h.saved⟩,l41.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m41,m40,m39,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem optionsYes (e : Boundary c p s) (h : At c p s t (c.base+204))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x ≠ 4#64) :
    ∃ u, Segment c.base c.caller t (optionsEvents c) u ∧ At c p s u (c.base+240) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x16 = t.regs.get? .x16 ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m51 := t
  have l51 : Live c p s m51 51 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex51 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 51 m51) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4
    rfl (put5 _ _)
  let m52 := advanceRegister c.base 51 m51 .x5 (4#64)
  obtain ⟨h51,l52⟩ := l51.writeReg (j:=52) e .x5 (4#64) rfl (by decide) rfl ex51
  have r51 : Recorded c (event c.base 51) m51 m52 := h51.recorded rfl
  have p52_15 : m52.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m52,m51,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p52_5 : m52.regs.get? .x5 = some (4#64) := by
    simp (disch := decide) only [m52,m51,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run52 := (stepBranch (j:=60) (k:=53) e l52 32
    (.Regidx 15) (.Regidx 5) .BNE (x) (4#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p52_15)) (reg5 _ _ ((prepare_read (by decide)).trans p52_5))).1
  have test52 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (4#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test52] at run52
  let m60 := redirect c.base 52 60 m52
  obtain ⟨h52,l60⟩ := l52.taken (j:=60) e run52
  have r52 : Recorded c (event c.base 52) m52 m60 := h52.recorded rfl
  refine ⟨m60,(r51 (r52 (.done _))),⟨⟨l60.stable,h.frame,h.saved⟩,l60.pc,?_⟩,rfl,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m60,m52,m51,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem optionsNo (e : Boundary c p s) (h : At c p s t (c.base+204))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x = 4#64) :
    ∃ u, Segment c.base c.caller t (optionsEvents c) u ∧ At c p s u (c.base+212) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x16 = t.regs.get? .x16 ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m51 := t
  have l51 : Live c p s m51 51 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex51 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 51 m51) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4
    rfl (put5 _ _)
  let m52 := advanceRegister c.base 51 m51 .x5 (4#64)
  obtain ⟨h51,l52⟩ := l51.writeReg (j:=52) e .x5 (4#64) rfl (by decide) rfl ex51
  have r51 : Recorded c (event c.base 51) m51 m52 := h51.recorded rfl
  have p52_15 : m52.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m52,m51,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p52_5 : m52.regs.get? .x5 = some (4#64) := by
    simp (disch := decide) only [m52,m51,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run52 := (stepBranch (j:=60) (k:=53) e l52 32
    (.Regidx 15) (.Regidx 5) .BNE (x) (4#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p52_15)) (reg5 _ _ ((prepare_read (by decide)).trans p52_5))).1
  have test52 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (4#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test52] at run52
  let m53 := proceed c.base 52 m52
  obtain ⟨h52,l53⟩ := l52.fall (j:=53) e rfl run52
  have r52 : Recorded c (event c.base 52) m52 m53 := h52.recorded rfl
  refine ⟨m53,(r51 (r52 (.done _))),⟨⟨l53.stable,h.frame,h.saved⟩,l53.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m53,m52,m51,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


theorem wrongWireYes (e : Boundary c p s) (h : At c p s t (c.base+212))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 2#64) :
    ∃ u, Segment c.base c.caller t (wrongWireEvents c) u ∧ At c p s u (c.base+108) ∧
      (view p u) = (view p t) := by
  let m53 := t
  have l53 : Live c p s m53 53 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex53 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 53 m53) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m54 := advanceRegister c.base 53 m53 .x5 (2#64)
  obtain ⟨h53,l54⟩ := l53.writeReg (j:=54) e .x5 (2#64) rfl (by decide) rfl ex53
  have r53 : Recorded c (event c.base 53) m53 m54 := h53.recorded rfl
  have p54_16 : m54.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m54,m53,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p54_5 : m54.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m54,m53,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run54 := (stepBranch (j:=27) (k:=55) e l54 8084
    (.Regidx 16) (.Regidx 5) .BNE (x) (2#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p54_16)) (reg5 _ _ ((prepare_read (by decide)).trans p54_5))).1
  have test54 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (2#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test54] at run54
  let m27 := redirect c.base 54 27 m54
  obtain ⟨h54,l27⟩ := l54.taken (j:=27) e run54
  have r54 : Recorded c (event c.base 54) m54 m27 := h54.recorded rfl
  refine ⟨m27,(r53 (r54 (.done _))),⟨⟨l27.stable,h.frame,h.saved⟩,l27.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m27,m54,m53,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem wrongWireNo (e : Boundary c p s) (h : At c p s t (c.base+212))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 2#64) :
    ∃ u, Segment c.base c.caller t (wrongWireEvents c) u ∧ At c p s u (c.base+220) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m53 := t
  have l53 : Live c p s m53 53 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex53 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 53 m53) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m54 := advanceRegister c.base 53 m53 .x5 (2#64)
  obtain ⟨h53,l54⟩ := l53.writeReg (j:=54) e .x5 (2#64) rfl (by decide) rfl ex53
  have r53 : Recorded c (event c.base 53) m53 m54 := h53.recorded rfl
  have p54_16 : m54.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m54,m53,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p54_5 : m54.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m54,m53,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run54 := (stepBranch (j:=27) (k:=55) e l54 8084
    (.Regidx 16) (.Regidx 5) .BNE (x) (2#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p54_16)) (reg5 _ _ ((prepare_read (by decide)).trans p54_5))).1
  have test54 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (2#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test54] at run54
  let m55 := proceed c.base 54 m54
  obtain ⟨h54,l55⟩ := l54.fall (j:=55) e rfl run54
  have r54 : Recorded c (event c.base 54) m54 m55 := h54.recorded rfl
  refine ⟨m55,(r53 (r54 (.done _))),⟨⟨l55.stable,h.frame,h.saved⟩,l55.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m55,m54,m53,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


end Libp2p.RpcMsg.RISCV64
