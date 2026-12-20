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

theorem fullYes (e : Boundary c p s) (h : At c p s t (c.base+564))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (fullEvents c) u ∧ At c p s u (c.base+992) ∧
      (view p u) = (view p t) := by
  let m141 := t
  have l141 : Live c p s m141 141 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p141_16 : m141.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run141 := (stepBranch (j:=248) (k:=142) e l141 428
    (.Regidx 16) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p141_16)) rfl).1
  have test141 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test141] at run141
  let m248 := redirect c.base 141 248 m141
  obtain ⟨h141,l248⟩ := l141.taken (j:=248) e run141
  have r141 : Recorded c (event c.base 141) m141 m248 := h141.recorded rfl
  refine ⟨m248,(r141 (.done _)),⟨⟨l248.stable,h.frame,h.saved⟩,l248.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m248,m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem fullNo (e : Boundary c p s) (h : At c p s t (c.base+564))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (fullEvents c) u ∧ At c p s u (c.base+568) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m141 := t
  have l141 : Live c p s m141 141 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p141_16 : m141.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run141 := (stepBranch (j:=248) (k:=142) e l141 428
    (.Regidx 16) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p141_16)) rfl).1
  have test141 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test141] at run141
  let m142 := proceed c.base 141 m141
  obtain ⟨h141,l142⟩ := l141.fall (j:=142) e rfl run141
  have r141 : Recorded c (event c.base 141) m141 m142 := h141.recorded rfl
  refine ⟨m142,(r141 (.done _)),⟨⟨l142.stable,h.frame,h.saved⟩,l142.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m142,m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem vacantYes (e : Boundary c p s) (h : At c p s t (c.base+580))
    (in3 : t.regs.get? .x13 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (vacantEvents c) u ∧ At c p s u (c.base+600) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m145 := t
  have l145 : Live c p s m145 145 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p145_13 : m145.regs.get? .x13 = some (x) := by
    simp (disch := decide) only [m145,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3,show (7:Word) = 7#64 from rfl]
  have run145 := (stepBranch (j:=150) (k:=146) e l145 20
    (.Regidx 13) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p145_13)) rfl).1
  have test145 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test145] at run145
  let m150 := redirect c.base 145 150 m145
  obtain ⟨h145,l150⟩ := l145.taken (j:=150) e run145
  have r145 : Recorded c (event c.base 145) m145 m150 := h145.recorded rfl
  refine ⟨m150,(r145 (.done _)),⟨⟨l150.stable,h.frame,h.saved⟩,l150.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m150,m145,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3]

theorem vacantNo (e : Boundary c p s) (h : At c p s t (c.base+580))
    (in3 : t.regs.get? .x13 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (vacantEvents c) u ∧ At c p s u (c.base+584) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m145 := t
  have l145 : Live c p s m145 145 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p145_13 : m145.regs.get? .x13 = some (x) := by
    simp (disch := decide) only [m145,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3,show (7:Word) = 7#64 from rfl]
  have run145 := (stepBranch (j:=150) (k:=146) e l145 20
    (.Regidx 13) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p145_13)) rfl).1
  have test145 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test145] at run145
  let m146 := proceed c.base 145 m145
  obtain ⟨h145,l146⟩ := l145.fall (j:=146) e rfl run145
  have r145 : Recorded c (event c.base 145) m145 m146 := h145.recorded rfl
  refine ⟨m146,(r145 (.done _)),⟨⟨l146.stable,h.frame,h.saved⟩,l146.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m146,m145,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3]


theorem nextSlotYes (e : Boundary c p s) (h : At c p s t (c.base+596)) :
    ∃ u, Segment c.base c.caller t (nextSlotEvents c) u ∧ At c p s u (c.base+564) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m149 := t
  have l149 : Live c p s m149 149 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m141 := redirect c.base 149 141 m149
  obtain ⟨h149,l141⟩ := stepJump (j:=141) e l149 2097120 rfl rfl
  have r149 : Recorded c (event c.base 149) m149 m141 := h149.recorded rfl
  refine ⟨m141,(r149 (.done _)),⟨⟨l141.stable,h.frame,h.saved⟩,l141.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m141,m149,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.RpcMsg.RISCV64
