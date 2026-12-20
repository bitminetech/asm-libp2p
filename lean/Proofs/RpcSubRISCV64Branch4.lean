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

theorem foundYes (e : Boundary c p s) (h : At c p s t (c.base+408))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x ≠ 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (foundEvents c) u ∧ At c p s u (c.base+472) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m102 := t
  have l102 : Live c p s m102 102 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex102 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 102 m102) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m103 := advanceRegister c.base 102 m102 .x5 (18446744073709551615#64)
  obtain ⟨h102,l103⟩ := l102.writeReg (j:=103) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex102
  have r102 : Recorded c (event c.base 102) m102 m103 := h102.recorded rfl
  have p103_14 : m103.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m103,m102,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have p103_5 : m103.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m103,m102,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run103 := (stepBranch (j:=118) (k:=104) e l103 60
    (.Regidx 14) (.Regidx 5) .BNE (x) (18446744073709551615#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p103_14)) (reg5 _ _ ((prepare_read (by decide)).trans p103_5))).1
  have test103 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (18446744073709551615#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test103] at run103
  let m118 := redirect c.base 103 118 m103
  obtain ⟨h103,l118⟩ := l103.taken (j:=118) e run103
  have r103 : Recorded c (event c.base 103) m103 m118 := h103.recorded rfl
  refine ⟨m118,(r102 (r103 (.done _))),⟨⟨l118.stable,h.frame,h.saved⟩,l118.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m118,m103,m102,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]

theorem foundNo (e : Boundary c p s) (h : At c p s t (c.base+408))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x = 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (foundEvents c) u ∧ At c p s u (c.base+416) ∧
      (view p u) = (view p t) := by
  let m102 := t
  have l102 : Live c p s m102 102 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex102 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 102 m102) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m103 := advanceRegister c.base 102 m102 .x5 (18446744073709551615#64)
  obtain ⟨h102,l103⟩ := l102.writeReg (j:=103) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex102
  have r102 : Recorded c (event c.base 102) m102 m103 := h102.recorded rfl
  have p103_14 : m103.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m103,m102,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have p103_5 : m103.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m103,m102,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run103 := (stepBranch (j:=118) (k:=104) e l103 60
    (.Regidx 14) (.Regidx 5) .BNE (x) (18446744073709551615#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p103_14)) (reg5 _ _ ((prepare_read (by decide)).trans p103_5))).1
  have test103 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (18446744073709551615#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test103] at run103
  let m104 := proceed c.base 103 m103
  obtain ⟨h103,l104⟩ := l103.fall (j:=104) e rfl run103
  have r103 : Recorded c (event c.base 103) m103 m104 := h103.recorded rfl
  refine ⟨m104,(r102 (r103 (.done _))),⟨⟨l104.stable,h.frame,h.saved⟩,l104.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m104,m103,m102,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem missingYes (e : Boundary c p s) (h : At c p s t (c.base+420))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (missingEvents c) u ∧ At c p s u (c.base+924) ∧
      (view p u) = (view p t) := by
  let m105 := t
  have l105 : Live c p s m105 105 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p105_16 : m105.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m105,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run105 := (stepBranch (j:=231) (k:=106) e l105 504
    (.Regidx 16) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p105_16)) rfl).1
  have test105 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test105] at run105
  let m231 := redirect c.base 105 231 m105
  obtain ⟨h105,l231⟩ := l105.taken (j:=231) e run105
  have r105 : Recorded c (event c.base 105) m105 m231 := h105.recorded rfl
  refine ⟨m231,(r105 (.done _)),⟨⟨l231.stable,h.frame,h.saved⟩,l231.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m231,m105,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem missingNo (e : Boundary c p s) (h : At c p s t (c.base+420))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (missingEvents c) u ∧ At c p s u (c.base+424) ∧
      (view p u) = (view p t) := by
  let m105 := t
  have l105 : Live c p s m105 105 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p105_16 : m105.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m105,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run105 := (stepBranch (j:=231) (k:=106) e l105 504
    (.Regidx 16) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p105_16)) rfl).1
  have test105 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test105] at run105
  let m106 := proceed c.base 105 m105
  obtain ⟨h105,l106⟩ := l105.fall (j:=106) e rfl run105
  have r105 : Recorded c (event c.base 105) m105 m106 := h105.recorded rfl
  refine ⟨m106,(r105 (.done _)),⟨⟨l106.stable,h.frame,h.saved⟩,l106.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m106,m105,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem fullYes (e : Boundary c p s) (h : At c p s t (c.base+444))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (fullEvents c) u ∧ At c p s u (c.base+924) ∧
      (view p u) = (view p t) := by
  let m111 := t
  have l111 : Live c p s m111 111 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p111_16 : m111.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m111,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run111 := (stepBranch (j:=231) (k:=112) e l111 480
    (.Regidx 16) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p111_16)) rfl).1
  have test111 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test111] at run111
  let m231 := redirect c.base 111 231 m111
  obtain ⟨h111,l231⟩ := l111.taken (j:=231) e run111
  have r111 : Recorded c (event c.base 111) m111 m231 := h111.recorded rfl
  refine ⟨m231,(r111 (.done _)),⟨⟨l231.stable,h.frame,h.saved⟩,l231.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m231,m111,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem fullNo (e : Boundary c p s) (h : At c p s t (c.base+444))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (fullEvents c) u ∧ At c p s u (c.base+448) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m111 := t
  have l111 : Live c p s m111 111 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p111_16 : m111.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m111,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run111 := (stepBranch (j:=231) (k:=112) e l111 480
    (.Regidx 16) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p111_16)) rfl).1
  have test111 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test111] at run111
  let m112 := proceed c.base 111 m111
  obtain ⟨h111,l112⟩ := l111.fall (j:=112) e rfl run111
  have r111 : Recorded c (event c.base 111) m111 m112 := h111.recorded rfl
  refine ⟨m112,(r111 (.done _)),⟨⟨l112.stable,h.frame,h.saved⟩,l112.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m112,m111,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem vacantYes (e : Boundary c p s) (h : At c p s t (c.base+452))
    (in7 : t.regs.get? .x17 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (vacantEvents c) u ∧ At c p s u (c.base+472) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m113 := t
  have l113 : Live c p s m113 113 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p113_17 : m113.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m113,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have run113 := (stepBranch (j:=118) (k:=114) e l113 20
    (.Regidx 17) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p113_17)) rfl).1
  have test113 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test113] at run113
  let m118 := redirect c.base 113 118 m113
  obtain ⟨h113,l118⟩ := l113.taken (j:=118) e run113
  have r113 : Recorded c (event c.base 113) m113 m118 := h113.recorded rfl
  refine ⟨m118,(r113 (.done _)),⟨⟨l118.stable,h.frame,h.saved⟩,l118.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m118,m113,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]

theorem vacantNo (e : Boundary c p s) (h : At c p s t (c.base+452))
    (in7 : t.regs.get? .x17 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (vacantEvents c) u ∧ At c p s u (c.base+456) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m113 := t
  have l113 : Live c p s m113 113 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p113_17 : m113.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m113,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have run113 := (stepBranch (j:=118) (k:=114) e l113 20
    (.Regidx 17) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p113_17)) rfl).1
  have test113 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test113] at run113
  let m114 := proceed c.base 113 m113
  obtain ⟨h113,l114⟩ := l113.fall (j:=114) e rfl run113
  have r113 : Recorded c (event c.base 113) m113 m114 := h113.recorded rfl
  refine ⟨m114,(r113 (.done _)),⟨⟨l114.stable,h.frame,h.saved⟩,l114.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m114,m113,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]


theorem nextSlotYes (e : Boundary c p s) (h : At c p s t (c.base+468)) :
    ∃ u, Segment c.base c.caller t (nextSlotEvents c) u ∧ At c p s u (c.base+444) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m117 := t
  have l117 : Live c p s m117 117 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m111 := redirect c.base 117 111 m117
  obtain ⟨h117,l111⟩ := stepJump (j:=111) e l117 2097128 rfl rfl
  have r117 : Recorded c (event c.base 117) m117 m111 := h117.recorded rfl
  refine ⟨m111,(r117 (.done _)),⟨⟨l111.stable,h.frame,h.saved⟩,l111.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m111,m117,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.RpcSub.RISCV64
