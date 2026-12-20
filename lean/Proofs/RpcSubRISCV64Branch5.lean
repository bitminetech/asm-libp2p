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

theorem transitionYes (e : Boundary c p s) (h : At c p s t (c.base+552))
    (in6 : t.regs.get? .x16 = some (x))
    (in7 : t.regs.get? .x17 = some (y)) (ok : x ≠ y) :
    ∃ u, Segment c.base c.caller t (transitionEvents c) u ∧ At c p s u (c.base+564) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m138 := t
  have l138 : Live c p s m138 138 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p138_16 : m138.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m138,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,in7,show (7:Word) = 7#64 from rfl]
  have p138_17 : m138.regs.get? .x17 = some (y) := by
    simp (disch := decide) only [m138,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,in7,show (7:Word) = 7#64 from rfl]
  have run138 := (stepBranch (j:=141) (k:=139) e l138 12
    (.Regidx 16) (.Regidx 17) .BNE (x) (y) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p138_16)) (reg17 _ _ ((prepare_read (by decide)).trans p138_17))).1
  have test138 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (y) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test138] at run138
  let m141 := redirect c.base 138 141 m138
  obtain ⟨h138,l141⟩ := l138.taken (j:=141) e run138
  have r138 : Recorded c (event c.base 138) m138 m141 := h138.recorded rfl
  refine ⟨m141,(r138 (.done _)),⟨⟨l141.stable,h.frame,h.saved⟩,l141.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m141,m138,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,in7]

theorem transitionNo (e : Boundary c p s) (h : At c p s t (c.base+552))
    (in6 : t.regs.get? .x16 = some (x))
    (in7 : t.regs.get? .x17 = some (y)) (ok : x = y) :
    ∃ u, Segment c.base c.caller t (transitionEvents c) u ∧ At c p s u (c.base+556) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m138 := t
  have l138 : Live c p s m138 138 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p138_16 : m138.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m138,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,in7,show (7:Word) = 7#64 from rfl]
  have p138_17 : m138.regs.get? .x17 = some (y) := by
    simp (disch := decide) only [m138,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,in7,show (7:Word) = 7#64 from rfl]
  have run138 := (stepBranch (j:=141) (k:=139) e l138 12
    (.Regidx 16) (.Regidx 17) .BNE (x) (y) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p138_16)) (reg17 _ _ ((prepare_read (by decide)).trans p138_17))).1
  have test138 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (y) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test138] at run138
  let m139 := proceed c.base 138 m138
  obtain ⟨h138,l139⟩ := l138.fall (j:=139) e rfl run138
  have r138 : Recorded c (event c.base 138) m138 m139 := h138.recorded rfl
  refine ⟨m139,(r138 (.done _)),⟨⟨l139.stable,h.frame,h.saved⟩,l139.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m139,m138,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,in7]


theorem inactiveYes (e : Boundary c p s) (h : At c p s t (c.base+556))
    (in7 : t.regs.get? .x17 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (inactiveEvents c) u ∧ At c p s u (c.base+924) ∧
      (view p u) = (view p t) := by
  let m139 := t
  have l139 : Live c p s m139 139 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p139_17 : m139.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m139,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have run139 := (stepBranch (j:=231) (k:=140) e l139 368
    (.Regidx 17) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p139_17)) rfl).1
  have test139 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test139] at run139
  let m231 := redirect c.base 139 231 m139
  obtain ⟨h139,l231⟩ := l139.taken (j:=231) e run139
  have r139 : Recorded c (event c.base 139) m139 m231 := h139.recorded rfl
  refine ⟨m231,(r139 (.done _)),⟨⟨l231.stable,h.frame,h.saved⟩,l231.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m231,m139,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]

theorem inactiveNo (e : Boundary c p s) (h : At c p s t (c.base+556))
    (in7 : t.regs.get? .x17 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (inactiveEvents c) u ∧ At c p s u (c.base+560) ∧
      (view p u) = (view p t) := by
  let m139 := t
  have l139 : Live c p s m139 139 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p139_17 : m139.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m139,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have run139 := (stepBranch (j:=231) (k:=140) e l139 368
    (.Regidx 17) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p139_17)) rfl).1
  have test139 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test139] at run139
  let m140 := proceed c.base 139 m139
  obtain ⟨h139,l140⟩ := l139.fall (j:=140) e rfl run139
  have r139 : Recorded c (event c.base 139) m139 m140 := h139.recorded rfl
  refine ⟨m140,(r139 (.done _)),⟨⟨l140.stable,h.frame,h.saved⟩,l140.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m140,m139,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]


theorem refreshYes (e : Boundary c p s) (h : At c p s t (c.base+560)) :
    ∃ u, Segment c.base c.caller t (refreshEvents c) u ∧ At c p s u (c.base+728) ∧
      (view p u) = (view p t) := by
  let m140 := t
  have l140 : Live c p s m140 140 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m182 := redirect c.base 140 182 m140
  obtain ⟨h140,l182⟩ := stepJump (j:=182) e l140 168 rfl rfl
  have r140 : Recorded c (event c.base 140) m140 m182 := h140.recorded rfl
  refine ⟨m182,(r140 (.done _)),⟨⟨l182.stable,h.frame,h.saved⟩,l182.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m182,m140,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem overflowYes (e : Boundary c p s) (h : At c p s t (c.base+584))
    (instatus : t.regs.get? .x10 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (overflowEvents c) u ∧ At c p s u (c.base+928) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 := by
  let m146 := t
  have l146 : Live c p s m146 146 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p146_10 : m146.regs.get? .x10 = some (x) := by
    simp (disch := decide) only [m146,advance_known,advance_other,store_other,redirected,proceeded,h.stack,instatus,show (7:Word) = 7#64 from rfl]
  have run146 := (stepBranch (j:=232) (k:=147) e l146 344
    (.Regidx 10) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg10 _ _ ((prepare_read (by decide)).trans p146_10)) rfl).1
  have test146 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test146] at run146
  let m232 := redirect c.base 146 232 m146
  obtain ⟨h146,l232⟩ := l146.taken (j:=232) e run146
  have r146 : Recorded c (event c.base 146) m146 m232 := h146.recorded rfl
  refine ⟨m232,(r146 (.done _)),⟨⟨l232.stable,h.frame,h.saved⟩,l232.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m232,m146,advance_known,advance_other,store_other,redirected,proceeded,h.stack,instatus]

theorem overflowNo (e : Boundary c p s) (h : At c p s t (c.base+584))
    (instatus : t.regs.get? .x10 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (overflowEvents c) u ∧ At c p s u (c.base+588) ∧
      (view p u) = (view p t) := by
  let m146 := t
  have l146 : Live c p s m146 146 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p146_10 : m146.regs.get? .x10 = some (x) := by
    simp (disch := decide) only [m146,advance_known,advance_other,store_other,redirected,proceeded,h.stack,instatus,show (7:Word) = 7#64 from rfl]
  have run146 := (stepBranch (j:=232) (k:=147) e l146 344
    (.Regidx 10) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg10 _ _ ((prepare_read (by decide)).trans p146_10)) rfl).1
  have test146 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test146] at run146
  let m147 := proceed c.base 146 m146
  obtain ⟨h146,l147⟩ := l146.fall (j:=147) e rfl run146
  have r146 : Recorded c (event c.base 146) m146 m147 := h146.recorded rfl
  refine ⟨m147,(r146 (.done _)),⟨⟨l147.stable,h.frame,h.saved⟩,l147.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m147,m146,advance_known,advance_other,store_other,redirected,proceeded,h.stack,instatus]


theorem publishMoreYes (e : Boundary c p s) (h : At c p s t (c.base+708))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (publishMoreEvents c) u ∧ At c p s u (c.base+688) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m177 := t
  have l177 : Live c p s m177 177 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p177_16 : m177.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m177,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run177 := (stepBranch (j:=172) (k:=178) e l177 8172
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p177_16)) rfl).1
  have test177 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test177] at run177
  let m172 := redirect c.base 177 172 m177
  obtain ⟨h177,l172⟩ := l177.taken (j:=172) e run177
  have r177 : Recorded c (event c.base 177) m177 m172 := h177.recorded rfl
  refine ⟨m172,(r177 (.done _)),⟨⟨l172.stable,h.frame,h.saved⟩,l172.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m172,m177,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem publishMoreNo (e : Boundary c p s) (h : At c p s t (c.base+708))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (publishMoreEvents c) u ∧ At c p s u (c.base+712) ∧
      (view p u) = (view p t) := by
  let m177 := t
  have l177 : Live c p s m177 177 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p177_16 : m177.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m177,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run177 := (stepBranch (j:=172) (k:=178) e l177 8172
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p177_16)) rfl).1
  have test177 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test177] at run177
  let m178 := proceed c.base 177 m177
  obtain ⟨h177,l178⟩ := l177.fall (j:=178) e rfl run177
  have r177 : Recorded c (event c.base 177) m177 m178 := h177.recorded rfl
  refine ⟨m178,(r177 (.done _)),⟨⟨l178.stable,h.frame,h.saved⟩,l178.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m178,m177,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


end Libp2p.RpcSub.RISCV64
