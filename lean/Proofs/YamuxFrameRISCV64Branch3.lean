import Models.YamuxFrameRISCV64Events
import Proofs.YamuxFrameRISCV64Scratch
noncomputable section

namespace Libp2p.YamuxFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem skipReleaseYes (e : Boundary c p s) (h : At c p s t (c.base+504))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (skipReleaseEvents c) u ∧ At c p s u (c.base+780) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 := by
  let m126 := t
  have l126 : Live c p s m126 126 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p126_16 : m126.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m126,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run126 := (stepBranch (j:=195) (k:=127) e l126 276
    (.Regidx 16) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p126_16)) rfl).1
  have test126 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test126] at run126
  let m195 := redirect c.base 126 195 m126
  obtain ⟨h126,l195⟩ := l126.taken (j:=195) e run126
  have r126 : Recorded c (event c.base 126) m126 m195 := h126.recorded rfl
  refine ⟨m195,(r126 (.done _)),⟨⟨l195.stable,h.frame,h.saved⟩,l195.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m195,m126,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem skipReleaseNo (e : Boundary c p s) (h : At c p s t (c.base+504))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (skipReleaseEvents c) u ∧ At c p s u (c.base+508) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x13 = t.regs.get? .x13 ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 := by
  let m126 := t
  have l126 : Live c p s m126 126 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p126_16 : m126.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m126,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run126 := (stepBranch (j:=195) (k:=127) e l126 276
    (.Regidx 16) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p126_16)) rfl).1
  have test126 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test126] at run126
  let m127 := proceed c.base 126 m126
  obtain ⟨h126,l127⟩ := l126.fall (j:=127) e rfl run126
  have r126 : Recorded c (event c.base 126) m126 m127 := h126.recorded rfl
  refine ⟨m127,(r126 (.done _)),⟨⟨l127.stable,h.frame,h.saved⟩,l127.pc,?_⟩,rfl,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m127,m126,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem noPrevYes (e : Boundary c p s) (h : At c p s t (c.base+624))
    (in7 : t.regs.get? .x17 = some (x)) (ok : x = 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (noPrevEvents c) u ∧ At c p s u (c.base+652) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x13 = t.regs.get? .x13 ∧
      u.regs.get? .x15 = t.regs.get? .x15 := by
  let m156 := t
  have l156 : Live c p s m156 156 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex156 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 156 m156) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m157 := advanceRegister c.base 156 m156 .x5 (18446744073709551615#64)
  obtain ⟨h156,l157⟩ := l156.writeReg (j:=157) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex156
  have r156 : Recorded c (event c.base 156) m156 m157 := h156.recorded rfl
  have p157_17 : m157.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m157,m156,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have p157_5 : m157.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m157,m156,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have run157 := (stepBranch (j:=163) (k:=158) e l157 24
    (.Regidx 17) (.Regidx 5) .BEQ (x) (18446744073709551615#64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p157_17)) (reg5 _ _ ((prepare_read (by decide)).trans p157_5))).1
  have test157 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (18446744073709551615#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test157] at run157
  let m163 := redirect c.base 157 163 m157
  obtain ⟨h157,l163⟩ := l157.taken (j:=163) e run157
  have r157 : Recorded c (event c.base 157) m157 m163 := h157.recorded rfl
  refine ⟨m163,(r156 (r157 (.done _))),⟨⟨l163.stable,h.frame,h.saved⟩,l163.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m163,m157,m156,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]

theorem noPrevNo (e : Boundary c p s) (h : At c p s t (c.base+624))
    (in7 : t.regs.get? .x17 = some (x)) (ok : x ≠ 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (noPrevEvents c) u ∧ At c p s u (c.base+632) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x13 = t.regs.get? .x13 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m156 := t
  have l156 : Live c p s m156 156 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex156 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 156 m156) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m157 := advanceRegister c.base 156 m156 .x5 (18446744073709551615#64)
  obtain ⟨h156,l157⟩ := l156.writeReg (j:=157) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex156
  have r156 : Recorded c (event c.base 156) m156 m157 := h156.recorded rfl
  have p157_17 : m157.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m157,m156,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have p157_5 : m157.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m157,m156,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have run157 := (stepBranch (j:=163) (k:=158) e l157 24
    (.Regidx 17) (.Regidx 5) .BEQ (x) (18446744073709551615#64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p157_17)) (reg5 _ _ ((prepare_read (by decide)).trans p157_5))).1
  have test157 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (18446744073709551615#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test157] at run157
  let m158 := proceed c.base 157 m157
  obtain ⟨h157,l158⟩ := l157.fall (j:=158) e rfl run157
  have r157 : Recorded c (event c.base 157) m157 m158 := h157.recorded rfl
  refine ⟨m158,(r156 (r157 (.done _))),⟨⟨l158.stable,h.frame,h.saved⟩,l158.pc,?_⟩,rfl,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m158,m157,m156,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]


theorem noNextYes (e : Boundary c p s) (h : At c p s t (c.base+668))
    (in7 : t.regs.get? .x17 = some (x)) (ok : x = 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (noNextEvents c) u ∧ At c p s u (c.base+696) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x13 = t.regs.get? .x13 := by
  let m167 := t
  have l167 : Live c p s m167 167 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex167 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 167 m167) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m168 := advanceRegister c.base 167 m167 .x5 (18446744073709551615#64)
  obtain ⟨h167,l168⟩ := l167.writeReg (j:=168) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex167
  have r167 : Recorded c (event c.base 167) m167 m168 := h167.recorded rfl
  have p168_17 : m168.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m168,m167,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have p168_5 : m168.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m168,m167,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have run168 := (stepBranch (j:=174) (k:=169) e l168 24
    (.Regidx 17) (.Regidx 5) .BEQ (x) (18446744073709551615#64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p168_17)) (reg5 _ _ ((prepare_read (by decide)).trans p168_5))).1
  have test168 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (18446744073709551615#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test168] at run168
  let m174 := redirect c.base 168 174 m168
  obtain ⟨h168,l174⟩ := l168.taken (j:=174) e run168
  have r168 : Recorded c (event c.base 168) m168 m174 := h168.recorded rfl
  refine ⟨m174,(r167 (r168 (.done _))),⟨⟨l174.stable,h.frame,h.saved⟩,l174.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m174,m168,m167,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]

theorem noNextNo (e : Boundary c p s) (h : At c p s t (c.base+668))
    (in7 : t.regs.get? .x17 = some (x)) (ok : x ≠ 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (noNextEvents c) u ∧ At c p s u (c.base+676) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x13 = t.regs.get? .x13 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m167 := t
  have l167 : Live c p s m167 167 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex167 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 167 m167) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m168 := advanceRegister c.base 167 m167 .x5 (18446744073709551615#64)
  obtain ⟨h167,l168⟩ := l167.writeReg (j:=168) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex167
  have r167 : Recorded c (event c.base 167) m167 m168 := h167.recorded rfl
  have p168_17 : m168.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m168,m167,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have p168_5 : m168.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m168,m167,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have run168 := (stepBranch (j:=174) (k:=169) e l168 24
    (.Regidx 17) (.Regidx 5) .BEQ (x) (18446744073709551615#64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p168_17)) (reg5 _ _ ((prepare_read (by decide)).trans p168_5))).1
  have test168 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (18446744073709551615#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test168] at run168
  let m169 := proceed c.base 168 m168
  obtain ⟨h168,l169⟩ := l168.fall (j:=169) e rfl run168
  have r168 : Recorded c (event c.base 168) m168 m169 := h168.recorded rfl
  refine ⟨m169,(r167 (r168 (.done _))),⟨⟨l169.stable,h.frame,h.saved⟩,l169.pc,?_⟩,rfl,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m169,m168,m167,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]


end Libp2p.YamuxFrame.RISCV64
