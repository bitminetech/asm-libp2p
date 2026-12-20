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

theorem missingYes (e : Boundary c p s) (h : At c p s t (c.base+392))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x = 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (missingEvents c) u ∧ At c p s u (c.base+992) ∧
      (view p u) = (view p t) := by
  let m98 := t
  have l98 : Live c p s m98 98 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex98 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 98 m98) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m99 := advanceRegister c.base 98 m98 .x5 (18446744073709551615#64)
  obtain ⟨h98,l99⟩ := l98.writeReg (j:=99) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex98
  have r98 : Recorded c (event c.base 98) m98 m99 := h98.recorded rfl
  have p99_14 : m99.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m99,m98,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have p99_5 : m99.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m99,m98,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run99 := (stepBranch (j:=248) (k:=100) e l99 596
    (.Regidx 14) (.Regidx 5) .BEQ (x) (18446744073709551615#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p99_14)) (reg5 _ _ ((prepare_read (by decide)).trans p99_5))).1
  have test99 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (18446744073709551615#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test99] at run99
  let m248 := redirect c.base 99 248 m99
  obtain ⟨h99,l248⟩ := l99.taken (j:=248) e run99
  have r99 : Recorded c (event c.base 99) m99 m248 := h99.recorded rfl
  refine ⟨m248,(r98 (r99 (.done _))),⟨⟨l248.stable,h.frame,h.saved⟩,l248.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m248,m99,m98,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]

theorem missingNo (e : Boundary c p s) (h : At c p s t (c.base+392))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x ≠ 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (missingEvents c) u ∧ At c p s u (c.base+400) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m98 := t
  have l98 : Live c p s m98 98 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex98 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 98 m98) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m99 := advanceRegister c.base 98 m98 .x5 (18446744073709551615#64)
  obtain ⟨h98,l99⟩ := l98.writeReg (j:=99) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex98
  have r98 : Recorded c (event c.base 98) m98 m99 := h98.recorded rfl
  have p99_14 : m99.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m99,m98,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have p99_5 : m99.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m99,m98,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run99 := (stepBranch (j:=248) (k:=100) e l99 596
    (.Regidx 14) (.Regidx 5) .BEQ (x) (18446744073709551615#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p99_14)) (reg5 _ _ ((prepare_read (by decide)).trans p99_5))).1
  have test99 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (18446744073709551615#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test99] at run99
  let m100 := proceed c.base 99 m99
  obtain ⟨h99,l100⟩ := l99.fall (j:=100) e rfl run99
  have r99 : Recorded c (event c.base 99) m99 m100 := h99.recorded rfl
  refine ⟨m100,(r98 (r99 (.done _))),⟨⟨l100.stable,h.frame,h.saved⟩,l100.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m100,m99,m98,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem inactiveYes (e : Boundary c p s) (h : At c p s t (c.base+432))
    (in7 : t.regs.get? .x17 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (inactiveEvents c) u ∧ At c p s u (c.base+992) ∧
      (view p u) = (view p t) := by
  let m108 := t
  have l108 : Live c p s m108 108 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p108_17 : m108.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m108,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have run108 := (stepBranch (j:=248) (k:=109) e l108 560
    (.Regidx 17) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p108_17)) rfl).1
  have test108 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test108] at run108
  let m248 := redirect c.base 108 248 m108
  obtain ⟨h108,l248⟩ := l108.taken (j:=248) e run108
  have r108 : Recorded c (event c.base 108) m108 m248 := h108.recorded rfl
  refine ⟨m248,(r108 (.done _)),⟨⟨l248.stable,h.frame,h.saved⟩,l248.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m248,m108,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]

theorem inactiveNo (e : Boundary c p s) (h : At c p s t (c.base+432))
    (in7 : t.regs.get? .x17 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (inactiveEvents c) u ∧ At c p s u (c.base+436) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 := by
  let m108 := t
  have l108 : Live c p s m108 108 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p108_17 : m108.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m108,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have run108 := (stepBranch (j:=248) (k:=109) e l108 560
    (.Regidx 17) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p108_17)) rfl).1
  have test108 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test108] at run108
  let m109 := proceed c.base 108 m108
  obtain ⟨h108,l109⟩ := l108.fall (j:=109) e rfl run108
  have r108 : Recorded c (event c.base 108) m108 m109 := h108.recorded rfl
  refine ⟨m109,(r108 (.done _)),⟨⟨l109.stable,h.frame,h.saved⟩,l109.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m109,m108,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]


theorem signedFieldYes (e : Boundary c p s) (h : At c p s t (c.base+440))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (signedFieldEvents c) u ∧ At c p s u (c.base+456) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 := by
  let m110 := t
  have l110 : Live c p s m110 110 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p110_14 : m110.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m110,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run110 := (stepBranch (j:=114) (k:=111) e l110 16
    (.Regidx 14) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p110_14)) rfl).1
  have test110 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test110] at run110
  let m114 := redirect c.base 110 114 m110
  obtain ⟨h110,l114⟩ := l110.taken (j:=114) e run110
  have r110 : Recorded c (event c.base 110) m110 m114 := h110.recorded rfl
  refine ⟨m114,(r110 (.done _)),⟨⟨l114.stable,h.frame,h.saved⟩,l114.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m114,m110,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]

theorem signedFieldNo (e : Boundary c p s) (h : At c p s t (c.base+440))
    (in4 : t.regs.get? .x14 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (signedFieldEvents c) u ∧ At c p s u (c.base+444) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 := by
  let m110 := t
  have l110 : Live c p s m110 110 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p110_14 : m110.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m110,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,show (7:Word) = 7#64 from rfl]
  have run110 := (stepBranch (j:=114) (k:=111) e l110 16
    (.Regidx 14) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p110_14)) rfl).1
  have test110 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test110] at run110
  let m111 := proceed c.base 110 m110
  obtain ⟨h110,l111⟩ := l110.fall (j:=111) e rfl run110
  have r110 : Recorded c (event c.base 110) m110 m111 := h110.recorded rfl
  refine ⟨m111,(r110 (.done _)),⟨⟨l111.stable,h.frame,h.saved⟩,l111.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m111,m110,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem smallDataYes (e : Boundary c p s) (h : At c p s t (c.base+452))
    (in5 : t.regs.get? .x15 = some (x))
    (in4 : t.regs.get? .x14 = some (y)) (ok : y ≤ x) :
    ∃ u, Segment c.base c.caller t (smallDataEvents c) u ∧ At c p s u (c.base+548) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 := by
  let m113 := t
  have l113 : Live c p s m113 113 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p113_15 : m113.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m113,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,in4,show (7:Word) = 7#64 from rfl]
  have p113_14 : m113.regs.get? .x14 = some (y) := by
    simp (disch := decide) only [m113,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,in4,show (7:Word) = 7#64 from rfl]
  have run113 := (stepBranch (j:=137) (k:=114) e l113 96
    (.Regidx 15) (.Regidx 14) .BGEU (x) (y) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p113_15)) (reg14 _ _ ((prepare_read (by decide)).trans p113_14))).1
  have test113 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (y) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test113] at run113
  let m137 := redirect c.base 113 137 m113
  obtain ⟨h113,l137⟩ := l113.taken (j:=137) e run113
  have r113 : Recorded c (event c.base 113) m113 m137 := h113.recorded rfl
  refine ⟨m137,(r113 (.done _)),⟨⟨l137.stable,h.frame,h.saved⟩,l137.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m137,m113,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,in4]

theorem smallDataNo (e : Boundary c p s) (h : At c p s t (c.base+452))
    (in5 : t.regs.get? .x15 = some (x))
    (in4 : t.regs.get? .x14 = some (y)) (ok : x < y) :
    ∃ u, Segment c.base c.caller t (smallDataEvents c) u ∧ At c p s u (c.base+456) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 := by
  let m113 := t
  have l113 : Live c p s m113 113 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p113_15 : m113.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m113,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,in4,show (7:Word) = 7#64 from rfl]
  have p113_14 : m113.regs.get? .x14 = some (y) := by
    simp (disch := decide) only [m113,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,in4,show (7:Word) = 7#64 from rfl]
  have run113 := (stepBranch (j:=137) (k:=114) e l113 96
    (.Regidx 15) (.Regidx 14) .BGEU (x) (y) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p113_15)) (reg14 _ _ ((prepare_read (by decide)).trans p113_14))).1
  have test113 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (y) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test113] at run113
  let m114 := proceed c.base 113 m113
  obtain ⟨h113,l114⟩ := l113.fall (j:=114) e rfl run113
  have r113 : Recorded c (event c.base 113) m113 m114 := h113.recorded rfl
  refine ⟨m114,(r113 (.done _)),⟨⟨l114.stable,h.frame,h.saved⟩,l114.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m114,m113,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,in4]


theorem rejectedYes (e : Boundary c p s) (h : At c p s t (c.base+544)) :
    ∃ u, Segment c.base c.caller t (rejectedEvents c) u ∧ At c p s u (c.base+992) ∧
      (view p u) = (view p t) := by
  let m136 := t
  have l136 : Live c p s m136 136 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m248 := redirect c.base 136 248 m136
  obtain ⟨h136,l248⟩ := stepJump (j:=248) e l136 448 rfl rfl
  have r136 : Recorded c (event c.base 136) m136 m248 := h136.recorded rfl
  refine ⟨m248,(r136 (.done _)),⟨⟨l248.stable,h.frame,h.saved⟩,l248.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m248,m136,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.RpcMsg.RISCV64
