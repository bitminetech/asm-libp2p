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

theorem emptyTopicYes (e : Boundary c p s) (h : At c p s t (c.base+300))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (emptyTopicEvents c) u ∧ At c p s u (c.base+992) ∧
      (view p u) = (view p t) := by
  let m75 := t
  have l75 : Live c p s m75 75 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p75_16 : m75.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m75,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run75 := (stepBranch (j:=248) (k:=76) e l75 692
    (.Regidx 16) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p75_16)) rfl).1
  have test75 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test75] at run75
  let m248 := redirect c.base 75 248 m75
  obtain ⟨h75,l248⟩ := l75.taken (j:=248) e run75
  have r75 : Recorded c (event c.base 75) m75 m248 := h75.recorded rfl
  refine ⟨m248,(r75 (.done _)),⟨⟨l248.stable,h.frame,h.saved⟩,l248.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m248,m75,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem emptyTopicNo (e : Boundary c p s) (h : At c p s t (c.base+300))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (emptyTopicEvents c) u ∧ At c p s u (c.base+304) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m75 := t
  have l75 : Live c p s m75 75 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p75_16 : m75.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m75,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run75 := (stepBranch (j:=248) (k:=76) e l75 692
    (.Regidx 16) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p75_16)) rfl).1
  have test75 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test75] at run75
  let m76 := proceed c.base 75 m75
  obtain ⟨h75,l76⟩ := l75.fall (j:=76) e rfl run75
  have r75 : Recorded c (event c.base 75) m75 m76 := h75.recorded rfl
  refine ⟨m76,(r75 (.done _)),⟨⟨l76.stable,h.frame,h.saved⟩,l76.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m76,m75,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem longTopicYes (e : Boundary c p s) (h : At c p s t (c.base+304))
    (in6 : t.regs.get? .x16 = some (x)) (ok : 257#64 ≤ x) :
    ∃ u, Segment c.base c.caller t (longTopicEvents c) u ∧ At c p s u (c.base+992) ∧
      (view p u) = (view p t) := by
  let m76 := t
  have l76 : Live c p s m76 76 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex76 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 76 m76) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 257
    rfl (put5 _ _)
  let m77 := advanceRegister c.base 76 m76 .x5 (257#64)
  obtain ⟨h76,l77⟩ := l76.writeReg (j:=77) e .x5 (257#64) rfl (by decide) rfl ex76
  have r76 : Recorded c (event c.base 76) m76 m77 := h76.recorded rfl
  have p77_16 : m77.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m77,m76,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p77_5 : m77.regs.get? .x5 = some (257#64) := by
    simp (disch := decide) only [m77,m76,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run77 := (stepBranch (j:=248) (k:=78) e l77 684
    (.Regidx 16) (.Regidx 5) .BGEU (x) (257#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p77_16)) (reg5 _ _ ((prepare_read (by decide)).trans p77_5))).1
  have test77 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (257#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test77] at run77
  let m248 := redirect c.base 77 248 m77
  obtain ⟨h77,l248⟩ := l77.taken (j:=248) e run77
  have r77 : Recorded c (event c.base 77) m77 m248 := h77.recorded rfl
  refine ⟨m248,(r76 (r77 (.done _))),⟨⟨l248.stable,h.frame,h.saved⟩,l248.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m248,m77,m76,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem longTopicNo (e : Boundary c p s) (h : At c p s t (c.base+304))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x < 257#64) :
    ∃ u, Segment c.base c.caller t (longTopicEvents c) u ∧ At c p s u (c.base+312) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m76 := t
  have l76 : Live c p s m76 76 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex76 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 76 m76) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 257
    rfl (put5 _ _)
  let m77 := advanceRegister c.base 76 m76 .x5 (257#64)
  obtain ⟨h76,l77⟩ := l76.writeReg (j:=77) e .x5 (257#64) rfl (by decide) rfl ex76
  have r76 : Recorded c (event c.base 76) m76 m77 := h76.recorded rfl
  have p77_16 : m77.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m77,m76,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p77_5 : m77.regs.get? .x5 = some (257#64) := by
    simp (disch := decide) only [m77,m76,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run77 := (stepBranch (j:=248) (k:=78) e l77 684
    (.Regidx 16) (.Regidx 5) .BGEU (x) (257#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p77_16)) (reg5 _ _ ((prepare_read (by decide)).trans p77_5))).1
  have test77 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (257#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test77] at run77
  let m78 := proceed c.base 77 m77
  obtain ⟨h77,l78⟩ := l77.fall (j:=78) e rfl run77
  have r77 : Recorded c (event c.base 77) m77 m78 := h77.recorded rfl
  refine ⟨m78,(r76 (r77 (.done _))),⟨⟨l78.stable,h.frame,h.saved⟩,l78.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m78,m77,m76,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem stageMoreYes (e : Boundary c p s) (h : At c p s t (c.base+352))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (stageMoreEvents c) u ∧ At c p s u (c.base+332) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m88 := t
  have l88 : Live c p s m88 88 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p88_16 : m88.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m88,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run88 := (stepBranch (j:=83) (k:=89) e l88 8172
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p88_16)) rfl).1
  have test88 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test88] at run88
  let m83 := redirect c.base 88 83 m88
  obtain ⟨h88,l83⟩ := l88.taken (j:=83) e run88
  have r88 : Recorded c (event c.base 88) m88 m83 := h88.recorded rfl
  refine ⟨m83,(r88 (.done _)),⟨⟨l83.stable,h.frame,h.saved⟩,l83.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m83,m88,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem stageMoreNo (e : Boundary c p s) (h : At c p s t (c.base+352))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (stageMoreEvents c) u ∧ At c p s u (c.base+356) ∧
      (view p u) = (view p t) := by
  let m88 := t
  have l88 : Live c p s m88 88 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p88_16 : m88.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m88,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run88 := (stepBranch (j:=83) (k:=89) e l88 8172
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p88_16)) rfl).1
  have test88 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test88] at run88
  let m89 := proceed c.base 88 m88
  obtain ⟨h88,l89⟩ := l88.fall (j:=89) e rfl run88
  have r88 : Recorded c (event c.base 88) m88 m89 := h88.recorded rfl
  refine ⟨m89,(r88 (.done _)),⟨⟨l89.stable,h.frame,h.saved⟩,l89.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m89,m88,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


end Libp2p.RpcMsg.RISCV64
