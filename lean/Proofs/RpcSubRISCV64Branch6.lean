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

theorem departureYes (e : Boundary c p s) (h : At c p s t (c.base+592))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (departureEvents c) u ∧ At c p s u (c.base+760) ∧
      (view p u) = (view p t) := by
  let m148 := t
  have l148 : Live c p s m148 148 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p148_16 : m148.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m148,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run148 := (stepBranch (j:=190) (k:=149) e l148 168
    (.Regidx 16) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p148_16)) rfl).1
  have test148 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test148] at run148
  let m190 := redirect c.base 148 190 m148
  obtain ⟨h148,l190⟩ := l148.taken (j:=190) e run148
  have r148 : Recorded c (event c.base 148) m148 m190 := h148.recorded rfl
  refine ⟨m190,(r148 (.done _)),⟨⟨l190.stable,h.frame,h.saved⟩,l190.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m190,m148,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem departureNo (e : Boundary c p s) (h : At c p s t (c.base+592))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (departureEvents c) u ∧ At c p s u (c.base+596) ∧
      (view p u) = (view p t) := by
  let m148 := t
  have l148 : Live c p s m148 148 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p148_16 : m148.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m148,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run148 := (stepBranch (j:=190) (k:=149) e l148 168
    (.Regidx 16) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p148_16)) rfl).1
  have test148 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test148] at run148
  let m149 := proceed c.base 148 m148
  obtain ⟨h148,l149⟩ := l148.fall (j:=149) e rfl run148
  have r148 : Recorded c (event c.base 148) m148 m149 := h148.recorded rfl
  refine ⟨m149,(r148 (.done _)),⟨⟨l149.stable,h.frame,h.saved⟩,l149.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m149,m148,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem existingYes (e : Boundary c p s) (h : At c p s t (c.base+600))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (existingEvents c) u ∧ At c p s u (c.base+712) ∧
      (view p u) = (view p t) := by
  let m150 := t
  have l150 : Live c p s m150 150 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex150 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 150 m150) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m151 := advanceRegister c.base 150 m150 .x5 (18446744073709551615#64)
  obtain ⟨h150,l151⟩ := l150.writeReg (j:=151) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex150
  have r150 : Recorded c (event c.base 150) m150 m151 := h150.recorded rfl
  have p151_16 : m151.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m151,m150,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p151_5 : m151.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m151,m150,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run151 := (stepBranch (j:=178) (k:=152) e l151 108
    (.Regidx 16) (.Regidx 5) .BNE (x) (18446744073709551615#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p151_16)) (reg5 _ _ ((prepare_read (by decide)).trans p151_5))).1
  have test151 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (18446744073709551615#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test151] at run151
  let m178 := redirect c.base 151 178 m151
  obtain ⟨h151,l178⟩ := l151.taken (j:=178) e run151
  have r151 : Recorded c (event c.base 151) m151 m178 := h151.recorded rfl
  refine ⟨m178,(r150 (r151 (.done _))),⟨⟨l178.stable,h.frame,h.saved⟩,l178.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m178,m151,m150,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem existingNo (e : Boundary c p s) (h : At c p s t (c.base+600))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (existingEvents c) u ∧ At c p s u (c.base+608) ∧
      (view p u) = (view p t) := by
  let m150 := t
  have l150 : Live c p s m150 150 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex150 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 150 m150) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m151 := advanceRegister c.base 150 m150 .x5 (18446744073709551615#64)
  obtain ⟨h150,l151⟩ := l150.writeReg (j:=151) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex150
  have r150 : Recorded c (event c.base 150) m150 m151 := h150.recorded rfl
  have p151_16 : m151.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m151,m150,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p151_5 : m151.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m151,m150,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run151 := (stepBranch (j:=178) (k:=152) e l151 108
    (.Regidx 16) (.Regidx 5) .BNE (x) (18446744073709551615#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p151_16)) (reg5 _ _ ((prepare_read (by decide)).trans p151_5))).1
  have test151 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (18446744073709551615#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test151] at run151
  let m152 := proceed c.base 151 m151
  obtain ⟨h151,l152⟩ := l151.fall (j:=152) e rfl run151
  have r151 : Recorded c (event c.base 151) m151 m152 := h151.recorded rfl
  refine ⟨m152,(r150 (r151 (.done _))),⟨⟨l152.stable,h.frame,h.saved⟩,l152.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m152,m151,m150,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem clearMoreYes (e : Boundary c p s) (h : At c p s t (c.base+668))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (clearMoreEvents c) u ∧ At c p s u (c.base+656) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x16 = t.regs.get? .x16 ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m167 := t
  have l167 : Live c p s m167 167 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p167_16 : m167.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m167,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run167 := (stepBranch (j:=164) (k:=168) e l167 8180
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p167_16)) rfl).1
  have test167 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test167] at run167
  let m164 := redirect c.base 167 164 m167
  obtain ⟨h167,l164⟩ := l167.taken (j:=164) e run167
  have r167 : Recorded c (event c.base 167) m167 m164 := h167.recorded rfl
  refine ⟨m164,(r167 (.done _)),⟨⟨l164.stable,h.frame,h.saved⟩,l164.pc,?_⟩,rfl,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m164,m167,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem clearMoreNo (e : Boundary c p s) (h : At c p s t (c.base+668))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (clearMoreEvents c) u ∧ At c p s u (c.base+672) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m167 := t
  have l167 : Live c p s m167 167 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p167_16 : m167.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m167,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run167 := (stepBranch (j:=164) (k:=168) e l167 8180
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p167_16)) rfl).1
  have test167 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test167] at run167
  let m168 := proceed c.base 167 m167
  obtain ⟨h167,l168⟩ := l167.fall (j:=168) e rfl run167
  have r167 : Recorded c (event c.base 167) m167 m168 := h167.recorded rfl
  refine ⟨m168,(r167 (.done _)),⟨⟨l168.stable,h.frame,h.saved⟩,l168.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m168,m167,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem updatedYes (e : Boundary c p s) (h : At c p s t (c.base+756)) :
    ∃ u, Segment c.base c.caller t (updatedEvents c) u ∧ At c p s u (c.base+924) ∧
      (view p u) = (view p t) := by
  let m189 := t
  have l189 : Live c p s m189 189 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m231 := redirect c.base 189 231 m189
  obtain ⟨h189,l231⟩ := stepJump (j:=231) e l189 168 rfl rfl
  have r189 : Recorded c (event c.base 189) m189 m231 := h189.recorded rfl
  refine ⟨m231,(r189 (.done _)),⟨⟨l231.stable,h.frame,h.saved⟩,l231.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m231,m189,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.RpcSub.RISCV64
