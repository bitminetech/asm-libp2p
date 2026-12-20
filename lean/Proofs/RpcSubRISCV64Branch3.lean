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

theorem emptyTopicYes (e : Boundary c p s) (h : At c p s t (c.base+316))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (emptyTopicEvents c) u ∧ At c p s u (c.base+924) ∧
      (view p u) = (view p t) := by
  let m79 := t
  have l79 : Live c p s m79 79 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p79_16 : m79.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m79,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run79 := (stepBranch (j:=231) (k:=80) e l79 608
    (.Regidx 16) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p79_16)) rfl).1
  have test79 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test79] at run79
  let m231 := redirect c.base 79 231 m79
  obtain ⟨h79,l231⟩ := l79.taken (j:=231) e run79
  have r79 : Recorded c (event c.base 79) m79 m231 := h79.recorded rfl
  refine ⟨m231,(r79 (.done _)),⟨⟨l231.stable,h.frame,h.saved⟩,l231.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m231,m79,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem emptyTopicNo (e : Boundary c p s) (h : At c p s t (c.base+316))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (emptyTopicEvents c) u ∧ At c p s u (c.base+320) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m79 := t
  have l79 : Live c p s m79 79 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p79_16 : m79.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m79,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run79 := (stepBranch (j:=231) (k:=80) e l79 608
    (.Regidx 16) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p79_16)) rfl).1
  have test79 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test79] at run79
  let m80 := proceed c.base 79 m79
  obtain ⟨h79,l80⟩ := l79.fall (j:=80) e rfl run79
  have r79 : Recorded c (event c.base 79) m79 m80 := h79.recorded rfl
  refine ⟨m80,(r79 (.done _)),⟨⟨l80.stable,h.frame,h.saved⟩,l80.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m80,m79,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem longTopicYes (e : Boundary c p s) (h : At c p s t (c.base+320))
    (in6 : t.regs.get? .x16 = some (x)) (ok : 257#64 ≤ x) :
    ∃ u, Segment c.base c.caller t (longTopicEvents c) u ∧ At c p s u (c.base+924) ∧
      (view p u) = (view p t) := by
  let m80 := t
  have l80 : Live c p s m80 80 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex80 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 80 m80) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 257
    rfl (put5 _ _)
  let m81 := advanceRegister c.base 80 m80 .x5 (257#64)
  obtain ⟨h80,l81⟩ := l80.writeReg (j:=81) e .x5 (257#64) rfl (by decide) rfl ex80
  have r80 : Recorded c (event c.base 80) m80 m81 := h80.recorded rfl
  have p81_16 : m81.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m81,m80,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p81_5 : m81.regs.get? .x5 = some (257#64) := by
    simp (disch := decide) only [m81,m80,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run81 := (stepBranch (j:=231) (k:=82) e l81 600
    (.Regidx 16) (.Regidx 5) .BGEU (x) (257#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p81_16)) (reg5 _ _ ((prepare_read (by decide)).trans p81_5))).1
  have test81 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (257#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test81] at run81
  let m231 := redirect c.base 81 231 m81
  obtain ⟨h81,l231⟩ := l81.taken (j:=231) e run81
  have r81 : Recorded c (event c.base 81) m81 m231 := h81.recorded rfl
  refine ⟨m231,(r80 (r81 (.done _))),⟨⟨l231.stable,h.frame,h.saved⟩,l231.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m231,m81,m80,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem longTopicNo (e : Boundary c p s) (h : At c p s t (c.base+320))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x < 257#64) :
    ∃ u, Segment c.base c.caller t (longTopicEvents c) u ∧ At c p s u (c.base+328) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m80 := t
  have l80 : Live c p s m80 80 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex80 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 80 m80) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 257
    rfl (put5 _ _)
  let m81 := advanceRegister c.base 80 m80 .x5 (257#64)
  obtain ⟨h80,l81⟩ := l80.writeReg (j:=81) e .x5 (257#64) rfl (by decide) rfl ex80
  have r80 : Recorded c (event c.base 80) m80 m81 := h80.recorded rfl
  have p81_16 : m81.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m81,m80,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p81_5 : m81.regs.get? .x5 = some (257#64) := by
    simp (disch := decide) only [m81,m80,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run81 := (stepBranch (j:=231) (k:=82) e l81 600
    (.Regidx 16) (.Regidx 5) .BGEU (x) (257#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p81_16)) (reg5 _ _ ((prepare_read (by decide)).trans p81_5))).1
  have test81 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (257#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test81] at run81
  let m82 := proceed c.base 81 m81
  obtain ⟨h81,l82⟩ := l81.fall (j:=82) e rfl run81
  have r81 : Recorded c (event c.base 81) m81 m82 := h81.recorded rfl
  refine ⟨m82,(r80 (r81 (.done _))),⟨⟨l82.stable,h.frame,h.saved⟩,l82.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m82,m81,m80,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem stageMoreYes (e : Boundary c p s) (h : At c p s t (c.base+368))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (stageMoreEvents c) u ∧ At c p s u (c.base+348) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m92 := t
  have l92 : Live c p s m92 92 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p92_16 : m92.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m92,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run92 := (stepBranch (j:=87) (k:=93) e l92 8172
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p92_16)) rfl).1
  have test92 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test92] at run92
  let m87 := redirect c.base 92 87 m92
  obtain ⟨h92,l87⟩ := l92.taken (j:=87) e run92
  have r92 : Recorded c (event c.base 92) m92 m87 := h92.recorded rfl
  refine ⟨m87,(r92 (.done _)),⟨⟨l87.stable,h.frame,h.saved⟩,l87.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m87,m92,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem stageMoreNo (e : Boundary c p s) (h : At c p s t (c.base+368))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (stageMoreEvents c) u ∧ At c p s u (c.base+372) ∧
      (view p u) = (view p t) := by
  let m92 := t
  have l92 : Live c p s m92 92 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p92_16 : m92.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m92,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run92 := (stepBranch (j:=87) (k:=93) e l92 8172
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p92_16)) rfl).1
  have test92 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test92] at run92
  let m93 := proceed c.base 92 m92
  obtain ⟨h92,l93⟩ := l92.fall (j:=93) e rfl run92
  have r92 : Recorded c (event c.base 92) m92 m93 := h92.recorded rfl
  refine ⟨m93,(r92 (.done _)),⟨⟨l93.stable,h.frame,h.saved⟩,l93.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m93,m92,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


end Libp2p.RpcSub.RISCV64
