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

theorem parsedYes (e : Boundary c p s) (h : At c p s t (c.base+148))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (parsedEvents c) u ∧ At c p s u (c.base+312) ∧
      (view p u) = (view p t) := by
  let m37 := t
  have l37 : Live c p s m37 37 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p37_14 : m37.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m37,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run37 := (stepBranch (j:=78) (k:=38) e l37 164
    (.Regidx 14) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p37_14)) rfl).1
  have test37 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test37] at run37
  let m78 := redirect c.base 37 78 m37
  obtain ⟨h37,l78⟩ := l37.taken (j:=78) e run37
  have r37 : Recorded c (event c.base 37) m37 m78 := h37.recorded rfl
  refine ⟨m78,(r37 (.done _)),⟨⟨l78.stable,h.frame,h.saved⟩,l78.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m78,m37,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]

theorem parsedNo (e : Boundary c p s) (h : At c p s t (c.base+148))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (parsedEvents c) u ∧ At c p s u (c.base+152) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m37 := t
  have l37 : Live c p s m37 37 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p37_14 : m37.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m37,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run37 := (stepBranch (j:=78) (k:=38) e l37 164
    (.Regidx 14) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p37_14)) rfl).1
  have test37 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test37] at run37
  let m38 := proceed c.base 37 m37
  obtain ⟨h37,l38⟩ := l37.fall (j:=38) e rfl run37
  have r37 : Recorded c (event c.base 37) m37 m38 := h37.recorded rfl
  refine ⟨m38,(r37 (.done _)),⟨⟨l38.stable,h.frame,h.saved⟩,l38.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m38,m37,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem malformedYes (e : Boundary c p s) (h : At c p s t (c.base+152))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x ≠ 1#64) :
    ∃ u, Segment c.base c.caller t (malformedEvents c) u ∧ At c p s u (c.base+924) ∧
      (view p u) = (view p t) := by
  let m38 := t
  have l38 : Live c p s m38 38 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex38 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 38 m38) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
    rfl (put5 _ _)
  let m39 := advanceRegister c.base 38 m38 .x5 (1#64)
  obtain ⟨h38,l39⟩ := l38.writeReg (j:=39) e .x5 (1#64) rfl (by decide) rfl ex38
  have r38 : Recorded c (event c.base 38) m38 m39 := h38.recorded rfl
  have p39_14 : m39.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m39,m38,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have p39_5 : m39.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m39,m38,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run39 := (stepBranch (j:=231) (k:=40) e l39 768
    (.Regidx 14) (.Regidx 5) .BNE (x) (1#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p39_14)) (reg5 _ _ ((prepare_read (by decide)).trans p39_5))).1
  have test39 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (1#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test39] at run39
  let m231 := redirect c.base 39 231 m39
  obtain ⟨h39,l231⟩ := l39.taken (j:=231) e run39
  have r39 : Recorded c (event c.base 39) m39 m231 := h39.recorded rfl
  refine ⟨m231,(r38 (r39 (.done _))),⟨⟨l231.stable,h.frame,h.saved⟩,l231.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m231,m39,m38,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]

theorem malformedNo (e : Boundary c p s) (h : At c p s t (c.base+152))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x = 1#64) :
    ∃ u, Segment c.base c.caller t (malformedEvents c) u ∧ At c p s u (c.base+160) ∧
      (view p u) = (view p t) := by
  let m38 := t
  have l38 : Live c p s m38 38 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex38 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 38 m38) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
    rfl (put5 _ _)
  let m39 := advanceRegister c.base 38 m38 .x5 (1#64)
  obtain ⟨h38,l39⟩ := l38.writeReg (j:=39) e .x5 (1#64) rfl (by decide) rfl ex38
  have r38 : Recorded c (event c.base 38) m38 m39 := h38.recorded rfl
  have p39_14 : m39.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m39,m38,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have p39_5 : m39.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m39,m38,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run39 := (stepBranch (j:=231) (k:=40) e l39 768
    (.Regidx 14) (.Regidx 5) .BNE (x) (1#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p39_14)) (reg5 _ _ ((prepare_read (by decide)).trans p39_5))).1
  have test39 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (1#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test39] at run39
  let m40 := proceed c.base 39 m39
  obtain ⟨h39,l40⟩ := l39.fall (j:=40) e rfl run39
  have r39 : Recorded c (event c.base 39) m39 m40 := h39.recorded rfl
  refine ⟨m40,(r38 (r39 (.done _))),⟨⟨l40.stable,h.frame,h.saved⟩,l40.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m40,m39,m38,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem optionsYes (e : Boundary c p s) (h : At c p s t (c.base+200))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x ≠ 2#64) :
    ∃ u, Segment c.base c.caller t (optionsEvents c) u ∧ At c p s u (c.base+236) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x16 = t.regs.get? .x16 ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m50 := t
  have l50 : Live c p s m50 50 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex50 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 50 m50) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m51 := advanceRegister c.base 50 m50 .x5 (2#64)
  obtain ⟨h50,l51⟩ := l50.writeReg (j:=51) e .x5 (2#64) rfl (by decide) rfl ex50
  have r50 : Recorded c (event c.base 50) m50 m51 := h50.recorded rfl
  have p51_15 : m51.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p51_5 : m51.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run51 := (stepBranch (j:=59) (k:=52) e l51 32
    (.Regidx 15) (.Regidx 5) .BNE (x) (2#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p51_15)) (reg5 _ _ ((prepare_read (by decide)).trans p51_5))).1
  have test51 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (2#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test51] at run51
  let m59 := redirect c.base 51 59 m51
  obtain ⟨h51,l59⟩ := l51.taken (j:=59) e run51
  have r51 : Recorded c (event c.base 51) m51 m59 := h51.recorded rfl
  refine ⟨m59,(r50 (r51 (.done _))),⟨⟨l59.stable,h.frame,h.saved⟩,l59.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m59,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem optionsNo (e : Boundary c p s) (h : At c p s t (c.base+200))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x = 2#64) :
    ∃ u, Segment c.base c.caller t (optionsEvents c) u ∧ At c p s u (c.base+208) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x16 = t.regs.get? .x16 ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m50 := t
  have l50 : Live c p s m50 50 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex50 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 50 m50) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m51 := advanceRegister c.base 50 m50 .x5 (2#64)
  obtain ⟨h50,l51⟩ := l50.writeReg (j:=51) e .x5 (2#64) rfl (by decide) rfl ex50
  have r50 : Recorded c (event c.base 50) m50 m51 := h50.recorded rfl
  have p51_15 : m51.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p51_5 : m51.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run51 := (stepBranch (j:=59) (k:=52) e l51 32
    (.Regidx 15) (.Regidx 5) .BNE (x) (2#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p51_15)) (reg5 _ _ ((prepare_read (by decide)).trans p51_5))).1
  have test51 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (2#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test51] at run51
  let m52 := proceed c.base 51 m51
  obtain ⟨h51,l52⟩ := l51.fall (j:=52) e rfl run51
  have r51 : Recorded c (event c.base 51) m51 m52 := h51.recorded rfl
  refine ⟨m52,(r50 (r51 (.done _))),⟨⟨l52.stable,h.frame,h.saved⟩,l52.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


theorem wrongWireYes (e : Boundary c p s) (h : At c p s t (c.base+208))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 2#64) :
    ∃ u, Segment c.base c.caller t (wrongWireEvents c) u ∧ At c p s u (c.base+104) ∧
      (view p u) = (view p t) := by
  let m52 := t
  have l52 : Live c p s m52 52 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex52 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 52 m52) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m53 := advanceRegister c.base 52 m52 .x5 (2#64)
  obtain ⟨h52,l53⟩ := l52.writeReg (j:=53) e .x5 (2#64) rfl (by decide) rfl ex52
  have r52 : Recorded c (event c.base 52) m52 m53 := h52.recorded rfl
  have p53_16 : m53.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m53,m52,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p53_5 : m53.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m53,m52,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run53 := (stepBranch (j:=26) (k:=54) e l53 8084
    (.Regidx 16) (.Regidx 5) .BNE (x) (2#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p53_16)) (reg5 _ _ ((prepare_read (by decide)).trans p53_5))).1
  have test53 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (2#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test53] at run53
  let m26 := redirect c.base 53 26 m53
  obtain ⟨h53,l26⟩ := l53.taken (j:=26) e run53
  have r53 : Recorded c (event c.base 53) m53 m26 := h53.recorded rfl
  refine ⟨m26,(r52 (r53 (.done _))),⟨⟨l26.stable,h.frame,h.saved⟩,l26.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m26,m53,m52,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem wrongWireNo (e : Boundary c p s) (h : At c p s t (c.base+208))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 2#64) :
    ∃ u, Segment c.base c.caller t (wrongWireEvents c) u ∧ At c p s u (c.base+216) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m52 := t
  have l52 : Live c p s m52 52 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex52 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 52 m52) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m53 := advanceRegister c.base 52 m52 .x5 (2#64)
  obtain ⟨h52,l53⟩ := l52.writeReg (j:=53) e .x5 (2#64) rfl (by decide) rfl ex52
  have r52 : Recorded c (event c.base 52) m52 m53 := h52.recorded rfl
  have p53_16 : m53.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m53,m52,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p53_5 : m53.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m53,m52,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run53 := (stepBranch (j:=26) (k:=54) e l53 8084
    (.Regidx 16) (.Regidx 5) .BNE (x) (2#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p53_16)) (reg5 _ _ ((prepare_read (by decide)).trans p53_5))).1
  have test53 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (2#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test53] at run53
  let m54 := proceed c.base 53 m53
  obtain ⟨h53,l54⟩ := l53.fall (j:=54) e rfl run53
  have r53 : Recorded c (event c.base 53) m53 m54 := h53.recorded rfl
  refine ⟨m54,(r52 (r53 (.done _))),⟨⟨l54.stable,h.frame,h.saved⟩,l54.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m54,m53,m52,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


end Libp2p.RpcSub.RISCV64
