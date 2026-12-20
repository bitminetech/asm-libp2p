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

theorem absentGroupYes (e : Boundary c p s) (h : At c p s t (c.base+340))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (absentGroupEvents c) u ∧ At c p s u (c.base+752) ∧
      (view p u) = (view p t) := by
  let m85 := t
  have l85 : Live c p s m85 85 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p85_15 : m85.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m85,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run85 := (stepBranch (j:=188) (k:=86) e l85 412
    (.Regidx 15) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p85_15)) rfl).1
  have test85 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test85] at run85
  let m188 := redirect c.base 85 188 m85
  obtain ⟨h85,l188⟩ := l85.taken (j:=188) e run85
  have r85 : Recorded c (event c.base 85) m85 m188 := h85.recorded rfl
  refine ⟨m188,(r85 (.done _)),⟨⟨l188.stable,h.frame,h.saved⟩,l188.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m188,m85,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem absentGroupNo (e : Boundary c p s) (h : At c p s t (c.base+340))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (absentGroupEvents c) u ∧ At c p s u (c.base+344) ∧
      (view p u) = (view p t) := by
  let m85 := t
  have l85 : Live c p s m85 85 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p85_15 : m85.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m85,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run85 := (stepBranch (j:=188) (k:=86) e l85 412
    (.Regidx 15) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p85_15)) rfl).1
  have test85 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test85] at run85
  let m86 := proceed c.base 85 m85
  obtain ⟨h85,l86⟩ := l85.fall (j:=86) e rfl run85
  have r85 : Recorded c (event c.base 85) m85 m86 := h85.recorded rfl
  refine ⟨m86,(r85 (.done _)),⟨⟨l86.stable,h.frame,h.saved⟩,l86.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m86,m85,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


theorem emptyTopicYes (e : Boundary c p s) (h : At c p s t (c.base+348))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (emptyTopicEvents c) u ∧ At c p s u (c.base+752) ∧
      (view p u) = (view p t) := by
  let m87 := t
  have l87 : Live c p s m87 87 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p87_16 : m87.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m87,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run87 := (stepBranch (j:=188) (k:=88) e l87 404
    (.Regidx 16) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p87_16)) rfl).1
  have test87 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test87] at run87
  let m188 := redirect c.base 87 188 m87
  obtain ⟨h87,l188⟩ := l87.taken (j:=188) e run87
  have r87 : Recorded c (event c.base 87) m87 m188 := h87.recorded rfl
  refine ⟨m188,(r87 (.done _)),⟨⟨l188.stable,h.frame,h.saved⟩,l188.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m188,m87,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem emptyTopicNo (e : Boundary c p s) (h : At c p s t (c.base+348))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (emptyTopicEvents c) u ∧ At c p s u (c.base+352) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m87 := t
  have l87 : Live c p s m87 87 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p87_16 : m87.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m87,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run87 := (stepBranch (j:=188) (k:=88) e l87 404
    (.Regidx 16) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p87_16)) rfl).1
  have test87 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test87] at run87
  let m88 := proceed c.base 87 m87
  obtain ⟨h87,l88⟩ := l87.fall (j:=88) e rfl run87
  have r87 : Recorded c (event c.base 87) m87 m88 := h87.recorded rfl
  refine ⟨m88,(r87 (.done _)),⟨⟨l88.stable,h.frame,h.saved⟩,l88.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m88,m87,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem longTopicYes (e : Boundary c p s) (h : At c p s t (c.base+352))
    (in6 : t.regs.get? .x16 = some (x)) (ok : 257#64 ≤ x) :
    ∃ u, Segment c.base c.caller t (longTopicEvents c) u ∧ At c p s u (c.base+752) ∧
      (view p u) = (view p t) := by
  let m88 := t
  have l88 : Live c p s m88 88 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex88 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 88 m88) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 257
    rfl (put5 _ _)
  let m89 := advanceRegister c.base 88 m88 .x5 (257#64)
  obtain ⟨h88,l89⟩ := l88.writeReg (j:=89) e .x5 (257#64) rfl (by decide) rfl ex88
  have r88 : Recorded c (event c.base 88) m88 m89 := h88.recorded rfl
  have p89_16 : m89.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m89,m88,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p89_5 : m89.regs.get? .x5 = some (257#64) := by
    simp (disch := decide) only [m89,m88,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run89 := (stepBranch (j:=188) (k:=90) e l89 396
    (.Regidx 16) (.Regidx 5) .BGEU (x) (257#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p89_16)) (reg5 _ _ ((prepare_read (by decide)).trans p89_5))).1
  have test89 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (257#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test89] at run89
  let m188 := redirect c.base 89 188 m89
  obtain ⟨h89,l188⟩ := l89.taken (j:=188) e run89
  have r89 : Recorded c (event c.base 89) m89 m188 := h89.recorded rfl
  refine ⟨m188,(r88 (r89 (.done _))),⟨⟨l188.stable,h.frame,h.saved⟩,l188.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m188,m89,m88,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem longTopicNo (e : Boundary c p s) (h : At c p s t (c.base+352))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x < 257#64) :
    ∃ u, Segment c.base c.caller t (longTopicEvents c) u ∧ At c p s u (c.base+360) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m88 := t
  have l88 : Live c p s m88 88 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex88 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 88 m88) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 257
    rfl (put5 _ _)
  let m89 := advanceRegister c.base 88 m88 .x5 (257#64)
  obtain ⟨h88,l89⟩ := l88.writeReg (j:=89) e .x5 (257#64) rfl (by decide) rfl ex88
  have r88 : Recorded c (event c.base 88) m88 m89 := h88.recorded rfl
  have p89_16 : m89.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m89,m88,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p89_5 : m89.regs.get? .x5 = some (257#64) := by
    simp (disch := decide) only [m89,m88,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run89 := (stepBranch (j:=188) (k:=90) e l89 396
    (.Regidx 16) (.Regidx 5) .BGEU (x) (257#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p89_16)) (reg5 _ _ ((prepare_read (by decide)).trans p89_5))).1
  have test89 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (257#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test89] at run89
  let m90 := proceed c.base 89 m89
  obtain ⟨h89,l90⟩ := l89.fall (j:=90) e rfl run89
  have r89 : Recorded c (event c.base 89) m89 m90 := h89.recorded rfl
  refine ⟨m90,(r88 (r89 (.done _))),⟨⟨l90.stable,h.frame,h.saved⟩,l90.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m90,m89,m88,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem stageMoreYes (e : Boundary c p s) (h : At c p s t (c.base+400))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (stageMoreEvents c) u ∧ At c p s u (c.base+380) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m100 := t
  have l100 : Live c p s m100 100 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p100_16 : m100.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m100,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run100 := (stepBranch (j:=95) (k:=101) e l100 8172
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p100_16)) rfl).1
  have test100 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test100] at run100
  let m95 := redirect c.base 100 95 m100
  obtain ⟨h100,l95⟩ := l100.taken (j:=95) e run100
  have r100 : Recorded c (event c.base 100) m100 m95 := h100.recorded rfl
  refine ⟨m95,(r100 (.done _)),⟨⟨l95.stable,h.frame,h.saved⟩,l95.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m95,m100,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem stageMoreNo (e : Boundary c p s) (h : At c p s t (c.base+400))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (stageMoreEvents c) u ∧ At c p s u (c.base+404) ∧
      (view p u) = (view p t) := by
  let m100 := t
  have l100 : Live c p s m100 100 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p100_16 : m100.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m100,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run100 := (stepBranch (j:=95) (k:=101) e l100 8172
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p100_16)) rfl).1
  have test100 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test100] at run100
  let m101 := proceed c.base 100 m100
  obtain ⟨h100,l101⟩ := l100.fall (j:=101) e rfl run100
  have r100 : Recorded c (event c.base 100) m100 m101 := h100.recorded rfl
  refine ⟨m101,(r100 (.done _)),⟨⟨l101.stable,h.frame,h.saved⟩,l101.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m101,m100,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


end Libp2p.RpcPartial.RISCV64
