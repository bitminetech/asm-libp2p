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

theorem emptyMetadataYes (e : Boundary c p s) (h : At c p s t (c.base+672))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (emptyMetadataEvents c) u ∧ At c p s u (c.base+684) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m168 := t
  have l168 : Live c p s m168 168 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p168_16 : m168.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m168,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run168 := (stepBranch (j:=171) (k:=169) e l168 12
    (.Regidx 16) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p168_16)) rfl).1
  have test168 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test168] at run168
  let m171 := redirect c.base 168 171 m168
  obtain ⟨h168,l171⟩ := l168.taken (j:=171) e run168
  have r168 : Recorded c (event c.base 168) m168 m171 := h168.recorded rfl
  refine ⟨m171,(r168 (.done _)),⟨⟨l171.stable,h.frame,h.saved⟩,l171.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m171,m168,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem emptyMetadataNo (e : Boundary c p s) (h : At c p s t (c.base+672))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (emptyMetadataEvents c) u ∧ At c p s u (c.base+676) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m168 := t
  have l168 : Live c p s m168 168 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p168_16 : m168.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m168,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run168 := (stepBranch (j:=171) (k:=169) e l168 12
    (.Regidx 16) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p168_16)) rfl).1
  have test168 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test168] at run168
  let m169 := proceed c.base 168 m168
  obtain ⟨h168,l169⟩ := l168.fall (j:=169) e rfl run168
  have r168 : Recorded c (event c.base 168) m168 m169 := h168.recorded rfl
  refine ⟨m169,(r168 (.done _)),⟨⟨l169.stable,h.frame,h.saved⟩,l169.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m169,m168,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem emptyMessageYes (e : Boundary c p s) (h : At c p s t (c.base+692))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (emptyMessageEvents c) u ∧ At c p s u (c.base+704) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m173 := t
  have l173 : Live c p s m173 173 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p173_16 : m173.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m173,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run173 := (stepBranch (j:=176) (k:=174) e l173 12
    (.Regidx 16) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p173_16)) rfl).1
  have test173 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test173] at run173
  let m176 := redirect c.base 173 176 m173
  obtain ⟨h173,l176⟩ := l173.taken (j:=176) e run173
  have r173 : Recorded c (event c.base 173) m173 m176 := h173.recorded rfl
  refine ⟨m176,(r173 (.done _)),⟨⟨l176.stable,h.frame,h.saved⟩,l176.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m176,m173,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem emptyMessageNo (e : Boundary c p s) (h : At c p s t (c.base+692))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (emptyMessageEvents c) u ∧ At c p s u (c.base+696) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m173 := t
  have l173 : Live c p s m173 173 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p173_16 : m173.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m173,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run173 := (stepBranch (j:=176) (k:=174) e l173 12
    (.Regidx 16) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p173_16)) rfl).1
  have test173 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test173] at run173
  let m174 := proceed c.base 173 m173
  obtain ⟨h173,l174⟩ := l173.fall (j:=174) e rfl run173
  have r173 : Recorded c (event c.base 173) m173 m174 := h173.recorded rfl
  refine ⟨m174,(r173 (.done _)),⟨⟨l174.stable,h.frame,h.saved⟩,l174.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m174,m173,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem publishMoreYes (e : Boundary c p s) (h : At c p s t (c.base+740))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (publishMoreEvents c) u ∧ At c p s u (c.base+720) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m185 := t
  have l185 : Live c p s m185 185 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p185_16 : m185.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m185,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run185 := (stepBranch (j:=180) (k:=186) e l185 8172
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p185_16)) rfl).1
  have test185 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test185] at run185
  let m180 := redirect c.base 185 180 m185
  obtain ⟨h185,l180⟩ := l185.taken (j:=180) e run185
  have r185 : Recorded c (event c.base 185) m185 m180 := h185.recorded rfl
  refine ⟨m180,(r185 (.done _)),⟨⟨l180.stable,h.frame,h.saved⟩,l180.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m180,m185,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem publishMoreNo (e : Boundary c p s) (h : At c p s t (c.base+740))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (publishMoreEvents c) u ∧ At c p s u (c.base+744) ∧
      (view p u) = (view p t) := by
  let m185 := t
  have l185 : Live c p s m185 185 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p185_16 : m185.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m185,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run185 := (stepBranch (j:=180) (k:=186) e l185 8172
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p185_16)) rfl).1
  have test185 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test185] at run185
  let m186 := proceed c.base 185 m185
  obtain ⟨h185,l186⟩ := l185.fall (j:=186) e rfl run185
  have r185 : Recorded c (event c.base 185) m185 m186 := h185.recorded rfl
  refine ⟨m186,(r185 (.done _)),⟨⟨l186.stable,h.frame,h.saved⟩,l186.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m186,m185,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem acceptedYes (e : Boundary c p s) (h : At c p s t (c.base+748)) :
    ∃ u, Segment c.base c.caller t (acceptedEvents c) u ∧ At c p s u (c.base+756) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m187 := t
  have l187 : Live c p s m187 187 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m189 := redirect c.base 187 189 m187
  obtain ⟨h187,l189⟩ := stepJump (j:=189) e l187 8 rfl rfl
  have r187 : Recorded c (event c.base 187) m187 m189 := h187.recorded rfl
  refine ⟨m189,(r187 (.done _)),⟨⟨l189.stable,h.frame,h.saved⟩,l189.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m189,m187,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.RpcPartial.RISCV64
