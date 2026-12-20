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

theorem missingYes (e : Boundary c p s) (h : At c p s t (c.base+440))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x = 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (missingEvents c) u ∧ At c p s u (c.base+536) ∧
      (view p u) = (view p t) := by
  let m110 := t
  have l110 : Live c p s m110 110 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex110 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 110 m110) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m111 := advanceRegister c.base 110 m110 .x5 (18446744073709551615#64)
  obtain ⟨h110,l111⟩ := l110.writeReg (j:=111) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex110
  have r110 : Recorded c (event c.base 110) m110 m111 := h110.recorded rfl
  have p111_14 : m111.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m111,m110,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have p111_5 : m111.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m111,m110,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run111 := (stepBranch (j:=134) (k:=112) e l111 92
    (.Regidx 14) (.Regidx 5) .BEQ (x) (18446744073709551615#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p111_14)) (reg5 _ _ ((prepare_read (by decide)).trans p111_5))).1
  have test111 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (18446744073709551615#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test111] at run111
  let m134 := redirect c.base 111 134 m111
  obtain ⟨h111,l134⟩ := l111.taken (j:=134) e run111
  have r111 : Recorded c (event c.base 111) m111 m134 := h111.recorded rfl
  refine ⟨m134,(r110 (r111 (.done _))),⟨⟨l134.stable,h.frame,h.saved⟩,l134.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m134,m111,m110,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]

theorem missingNo (e : Boundary c p s) (h : At c p s t (c.base+440))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x ≠ 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (missingEvents c) u ∧ At c p s u (c.base+448) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m110 := t
  have l110 : Live c p s m110 110 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex110 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 110 m110) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m111 := advanceRegister c.base 110 m110 .x5 (18446744073709551615#64)
  obtain ⟨h110,l111⟩ := l110.writeReg (j:=111) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex110
  have r110 : Recorded c (event c.base 110) m110 m111 := h110.recorded rfl
  have p111_14 : m111.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m111,m110,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have p111_5 : m111.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m111,m110,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run111 := (stepBranch (j:=134) (k:=112) e l111 92
    (.Regidx 14) (.Regidx 5) .BEQ (x) (18446744073709551615#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p111_14)) (reg5 _ _ ((prepare_read (by decide)).trans p111_5))).1
  have test111 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (18446744073709551615#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test111] at run111
  let m112 := proceed c.base 111 m111
  obtain ⟨h111,l112⟩ := l111.fall (j:=112) e rfl run111
  have r111 : Recorded c (event c.base 111) m111 m112 := h111.recorded rfl
  refine ⟨m112,(r110 (r111 (.done _))),⟨⟨l112.stable,h.frame,h.saved⟩,l112.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m112,m111,m110,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem wantedYes (e : Boundary c p s) (h : At c p s t (c.base+532))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (wantedEvents c) u ∧ At c p s u (c.base+544) ∧
      (view p u) = (view p t) := by
  let m133 := t
  have l133 : Live c p s m133 133 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p133_15 : m133.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m133,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run133 := (stepBranch (j:=136) (k:=134) e l133 12
    (.Regidx 15) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p133_15)) rfl).1
  have test133 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test133] at run133
  let m136 := redirect c.base 133 136 m133
  obtain ⟨h133,l136⟩ := l133.taken (j:=136) e run133
  have r133 : Recorded c (event c.base 133) m133 m136 := h133.recorded rfl
  refine ⟨m136,(r133 (.done _)),⟨⟨l136.stable,h.frame,h.saved⟩,l136.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m136,m133,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem wantedNo (e : Boundary c p s) (h : At c p s t (c.base+532))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (wantedEvents c) u ∧ At c p s u (c.base+536) ∧
      (view p u) = (view p t) := by
  let m133 := t
  have l133 : Live c p s m133 133 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p133_15 : m133.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m133,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run133 := (stepBranch (j:=136) (k:=134) e l133 12
    (.Regidx 15) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p133_15)) rfl).1
  have test133 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test133] at run133
  let m134 := proceed c.base 133 m133
  obtain ⟨h133,l134⟩ := l133.fall (j:=134) e rfl run133
  have r133 : Recorded c (event c.base 133) m133 m134 := h133.recorded rfl
  refine ⟨m134,(r133 (.done _)),⟨⟨l134.stable,h.frame,h.saved⟩,l134.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m134,m133,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


theorem nothingLeftYes (e : Boundary c p s) (h : At c p s t (c.base+556))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (nothingLeftEvents c) u ∧ At c p s u (c.base+752) ∧
      (view p u) = (view p t) := by
  let m139 := t
  have l139 : Live c p s m139 139 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p139_14 : m139.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m139,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run139 := (stepBranch (j:=188) (k:=140) e l139 196
    (.Regidx 14) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p139_14)) rfl).1
  have test139 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test139] at run139
  let m188 := redirect c.base 139 188 m139
  obtain ⟨h139,l188⟩ := l139.taken (j:=188) e run139
  have r139 : Recorded c (event c.base 139) m139 m188 := h139.recorded rfl
  refine ⟨m188,(r139 (.done _)),⟨⟨l188.stable,h.frame,h.saved⟩,l188.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m188,m139,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]

theorem nothingLeftNo (e : Boundary c p s) (h : At c p s t (c.base+556))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (nothingLeftEvents c) u ∧ At c p s u (c.base+560) ∧
      (view p u) = (view p t) := by
  let m139 := t
  have l139 : Live c p s m139 139 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p139_14 : m139.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m139,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run139 := (stepBranch (j:=188) (k:=140) e l139 196
    (.Regidx 14) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p139_14)) rfl).1
  have test139 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test139] at run139
  let m140 := proceed c.base 139 m139
  obtain ⟨h139,l140⟩ := l139.fall (j:=140) e rfl run139
  have r139 : Recorded c (event c.base 139) m139 m140 := h139.recorded rfl
  refine ⟨m140,(r139 (.done _)),⟨⟨l140.stable,h.frame,h.saved⟩,l140.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m140,m139,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem overflowYes (e : Boundary c p s) (h : At c p s t (c.base+616))
    (instatus : t.regs.get? .x10 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (overflowEvents c) u ∧ At c p s u (c.base+768) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 := by
  let m154 := t
  have l154 : Live c p s m154 154 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p154_10 : m154.regs.get? .x10 = some (x) := by
    simp (disch := decide) only [m154,advance_known,advance_other,store_other,redirected,proceeded,h.stack,instatus,show (7:Word) = 7#64 from rfl]
  have run154 := (stepBranch (j:=192) (k:=155) e l154 152
    (.Regidx 10) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg10 _ _ ((prepare_read (by decide)).trans p154_10)) rfl).1
  have test154 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test154] at run154
  let m192 := redirect c.base 154 192 m154
  obtain ⟨h154,l192⟩ := l154.taken (j:=192) e run154
  have r154 : Recorded c (event c.base 154) m154 m192 := h154.recorded rfl
  refine ⟨m192,(r154 (.done _)),⟨⟨l192.stable,h.frame,h.saved⟩,l192.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m192,m154,advance_known,advance_other,store_other,redirected,proceeded,h.stack,instatus]

theorem overflowNo (e : Boundary c p s) (h : At c p s t (c.base+616))
    (instatus : t.regs.get? .x10 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (overflowEvents c) u ∧ At c p s u (c.base+620) ∧
      (view p u) = (view p t) := by
  let m154 := t
  have l154 : Live c p s m154 154 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p154_10 : m154.regs.get? .x10 = some (x) := by
    simp (disch := decide) only [m154,advance_known,advance_other,store_other,redirected,proceeded,h.stack,instatus,show (7:Word) = 7#64 from rfl]
  have run154 := (stepBranch (j:=192) (k:=155) e l154 152
    (.Regidx 10) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg10 _ _ ((prepare_read (by decide)).trans p154_10)) rfl).1
  have test154 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test154] at run154
  let m155 := proceed c.base 154 m154
  obtain ⟨h154,l155⟩ := l154.fall (j:=155) e rfl run154
  have r154 : Recorded c (event c.base 154) m154 m155 := h154.recorded rfl
  refine ⟨m155,(r154 (.done _)),⟨⟨l155.stable,h.frame,h.saved⟩,l155.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m155,m154,advance_known,advance_other,store_other,redirected,proceeded,h.stack,instatus]


end Libp2p.RpcPartial.RISCV64
