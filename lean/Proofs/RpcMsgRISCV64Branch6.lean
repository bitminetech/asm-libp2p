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

theorem enoughYes (e : Boundary c p s) (h : At c p s t (c.base+660))
    (in4 : t.regs.get? .x14 = some (x))
    (in7 : t.regs.get? .x17 = some (y)) (ok : y ≤ x) :
    ∃ u, Segment c.base c.caller t (enoughEvents c) u ∧ At c p s u (c.base+668) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x11 = t.regs.get? .x11 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x16 = t.regs.get? .x16 ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m165 := t
  have l165 : Live c p s m165 165 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p165_14 : m165.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m165,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7,show (7:Word) = 7#64 from rfl]
  have p165_17 : m165.regs.get? .x17 = some (y) := by
    simp (disch := decide) only [m165,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7,show (7:Word) = 7#64 from rfl]
  have run165 := (stepBranch (j:=167) (k:=166) e l165 8
    (.Regidx 14) (.Regidx 17) .BGEU (x) (y) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p165_14)) (reg17 _ _ ((prepare_read (by decide)).trans p165_17))).1
  have test165 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (y) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test165] at run165
  let m167 := redirect c.base 165 167 m165
  obtain ⟨h165,l167⟩ := l165.taken (j:=167) e run165
  have r165 : Recorded c (event c.base 165) m165 m167 := h165.recorded rfl
  refine ⟨m167,(r165 (.done _)),⟨⟨l167.stable,h.frame,h.saved⟩,l167.pc,?_⟩,rfl,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m167,m165,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]

theorem enoughNo (e : Boundary c p s) (h : At c p s t (c.base+660))
    (in4 : t.regs.get? .x14 = some (x))
    (in7 : t.regs.get? .x17 = some (y)) (ok : x < y) :
    ∃ u, Segment c.base c.caller t (enoughEvents c) u ∧ At c p s u (c.base+664) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 := by
  let m165 := t
  have l165 : Live c p s m165 165 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p165_14 : m165.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m165,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7,show (7:Word) = 7#64 from rfl]
  have p165_17 : m165.regs.get? .x17 = some (y) := by
    simp (disch := decide) only [m165,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7,show (7:Word) = 7#64 from rfl]
  have run165 := (stepBranch (j:=167) (k:=166) e l165 8
    (.Regidx 14) (.Regidx 17) .BGEU (x) (y) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p165_14)) (reg17 _ _ ((prepare_read (by decide)).trans p165_17))).1
  have test165 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (y) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test165] at run165
  let m166 := proceed c.base 165 m165
  obtain ⟨h165,l166⟩ := l165.fall (j:=166) e rfl run165
  have r165 : Recorded c (event c.base 165) m165 m166 := h165.recorded rfl
  refine ⟨m166,(r165 (.done _)),⟨⟨l166.stable,h.frame,h.saved⟩,l166.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m166,m165,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]


theorem overflowYes (e : Boundary c p s) (h : At c p s t (c.base+664)) :
    ∃ u, Segment c.base c.caller t (overflowEvents c) u ∧ At c p s u (c.base+996) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 := by
  let m166 := t
  have l166 : Live c p s m166 166 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m249 := redirect c.base 166 249 m166
  obtain ⟨h166,l249⟩ := stepJump (j:=249) e l166 332 rfl rfl
  have r166 : Recorded c (event c.base 166) m166 m249 := h166.recorded rfl
  refine ⟨m249,(r166 (.done _)),⟨⟨l249.stable,h.frame,h.saved⟩,l249.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m249,m166,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem exhaustedYes (e : Boundary c p s) (h : At c p s t (c.base+708))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (exhaustedEvents c) u ∧ At c p s u (c.base+992) ∧
      (view p u) = (view p t) := by
  let m177 := t
  have l177 : Live c p s m177 177 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p177_15 : m177.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m177,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run177 := (stepBranch (j:=248) (k:=178) e l177 284
    (.Regidx 15) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p177_15)) rfl).1
  have test177 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test177] at run177
  let m248 := redirect c.base 177 248 m177
  obtain ⟨h177,l248⟩ := l177.taken (j:=248) e run177
  have r177 : Recorded c (event c.base 177) m177 m248 := h177.recorded rfl
  refine ⟨m248,(r177 (.done _)),⟨⟨l248.stable,h.frame,h.saved⟩,l248.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m248,m177,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem exhaustedNo (e : Boundary c p s) (h : At c p s t (c.base+708))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (exhaustedEvents c) u ∧ At c p s u (c.base+712) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x15 = t.regs.get? .x15 := by
  let m177 := t
  have l177 : Live c p s m177 177 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p177_15 : m177.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m177,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run177 := (stepBranch (j:=248) (k:=178) e l177 284
    (.Regidx 15) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p177_15)) rfl).1
  have test177 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test177] at run177
  let m178 := proceed c.base 177 m177
  obtain ⟨h177,l178⟩ := l177.fall (j:=178) e rfl run177
  have r177 : Recorded c (event c.base 177) m177 m178 := h177.recorded rfl
  refine ⟨m178,(r177 (.done _)),⟨⟨l178.stable,h.frame,h.saved⟩,l178.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m178,m177,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


theorem zeroBytesYes (e : Boundary c p s) (h : At c p s t (c.base+724))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (zeroBytesEvents c) u ∧ At c p s u (c.base+760) ∧
      (view p u) = (view p t) := by
  let m181 := t
  have l181 : Live c p s m181 181 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p181_16 : m181.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m181,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run181 := (stepBranch (j:=190) (k:=182) e l181 36
    (.Regidx 16) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p181_16)) rfl).1
  have test181 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test181] at run181
  let m190 := redirect c.base 181 190 m181
  obtain ⟨h181,l190⟩ := l181.taken (j:=190) e run181
  have r181 : Recorded c (event c.base 181) m181 m190 := h181.recorded rfl
  refine ⟨m190,(r181 (.done _)),⟨⟨l190.stable,h.frame,h.saved⟩,l190.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m190,m181,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem zeroBytesNo (e : Boundary c p s) (h : At c p s t (c.base+724))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (zeroBytesEvents c) u ∧ At c p s u (c.base+728) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m181 := t
  have l181 : Live c p s m181 181 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p181_16 : m181.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m181,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run181 := (stepBranch (j:=190) (k:=182) e l181 36
    (.Regidx 16) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p181_16)) rfl).1
  have test181 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test181] at run181
  let m182 := proceed c.base 181 m181
  obtain ⟨h181,l182⟩ := l181.fall (j:=182) e rfl run181
  have r181 : Recorded c (event c.base 181) m181 m182 := h181.recorded rfl
  refine ⟨m182,(r181 (.done _)),⟨⟨l182.stable,h.frame,h.saved⟩,l182.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m182,m181,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


end Libp2p.RpcMsg.RISCV64
