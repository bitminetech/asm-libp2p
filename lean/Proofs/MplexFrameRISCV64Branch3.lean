import Models.MplexFrameRISCV64Events
import Proofs.MplexFrameRISCV64Scratch
noncomputable section

namespace Libp2p.MplexFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem skipReleaseYes (e : Boundary c p s) (h : At c p s t (c.base+420))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 4#64) :
    ∃ u, Segment c.base c.caller t (skipReleaseEvents c) u ∧ At c p s u (c.base+700) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 := by
  let m105 := t
  have l105 : Live c p s m105 105 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex105 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 105 m105) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4
    rfl (put5 _ _)
  let m106 := advanceRegister c.base 105 m105 .x5 (4#64)
  obtain ⟨h105,l106⟩ := l105.writeReg (j:=106) e .x5 (4#64) rfl (by decide) rfl ex105
  have r105 : Recorded c (event c.base 105) m105 m106 := h105.recorded rfl
  have p106_16 : m106.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m106,m105,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p106_5 : m106.regs.get? .x5 = some (4#64) := by
    simp (disch := decide) only [m106,m105,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run106 := (stepBranch (j:=175) (k:=107) e l106 276
    (.Regidx 16) (.Regidx 5) .BEQ (x) (4#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p106_16)) (reg5 _ _ ((prepare_read (by decide)).trans p106_5))).1
  have test106 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (4#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test106] at run106
  let m175 := redirect c.base 106 175 m106
  obtain ⟨h106,l175⟩ := l106.taken (j:=175) e run106
  have r106 : Recorded c (event c.base 106) m106 m175 := h106.recorded rfl
  refine ⟨m175,(r105 (r106 (.done _))),⟨⟨l175.stable,h.frame,h.saved⟩,l175.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m175,m106,m105,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem skipReleaseNo (e : Boundary c p s) (h : At c p s t (c.base+420))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 4#64) :
    ∃ u, Segment c.base c.caller t (skipReleaseEvents c) u ∧ At c p s u (c.base+428) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x13 = t.regs.get? .x13 ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 := by
  let m105 := t
  have l105 : Live c p s m105 105 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex105 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 105 m105) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4
    rfl (put5 _ _)
  let m106 := advanceRegister c.base 105 m105 .x5 (4#64)
  obtain ⟨h105,l106⟩ := l105.writeReg (j:=106) e .x5 (4#64) rfl (by decide) rfl ex105
  have r105 : Recorded c (event c.base 105) m105 m106 := h105.recorded rfl
  have p106_16 : m106.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m106,m105,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p106_5 : m106.regs.get? .x5 = some (4#64) := by
    simp (disch := decide) only [m106,m105,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run106 := (stepBranch (j:=175) (k:=107) e l106 276
    (.Regidx 16) (.Regidx 5) .BEQ (x) (4#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p106_16)) (reg5 _ _ ((prepare_read (by decide)).trans p106_5))).1
  have test106 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (4#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test106] at run106
  let m107 := proceed c.base 106 m106
  obtain ⟨h106,l107⟩ := l106.fall (j:=107) e rfl run106
  have r106 : Recorded c (event c.base 106) m106 m107 := h106.recorded rfl
  refine ⟨m107,(r105 (r106 (.done _))),⟨⟨l107.stable,h.frame,h.saved⟩,l107.pc,?_⟩,rfl,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m107,m106,m105,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem noPrevYes (e : Boundary c p s) (h : At c p s t (c.base+544))
    (in7 : t.regs.get? .x17 = some (x)) (ok : x = 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (noPrevEvents c) u ∧ At c p s u (c.base+572) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x13 = t.regs.get? .x13 ∧
      u.regs.get? .x15 = t.regs.get? .x15 := by
  let m136 := t
  have l136 : Live c p s m136 136 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex136 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 136 m136) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m137 := advanceRegister c.base 136 m136 .x5 (18446744073709551615#64)
  obtain ⟨h136,l137⟩ := l136.writeReg (j:=137) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex136
  have r136 : Recorded c (event c.base 136) m136 m137 := h136.recorded rfl
  have p137_17 : m137.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m137,m136,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have p137_5 : m137.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m137,m136,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have run137 := (stepBranch (j:=143) (k:=138) e l137 24
    (.Regidx 17) (.Regidx 5) .BEQ (x) (18446744073709551615#64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p137_17)) (reg5 _ _ ((prepare_read (by decide)).trans p137_5))).1
  have test137 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (18446744073709551615#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test137] at run137
  let m143 := redirect c.base 137 143 m137
  obtain ⟨h137,l143⟩ := l137.taken (j:=143) e run137
  have r137 : Recorded c (event c.base 137) m137 m143 := h137.recorded rfl
  refine ⟨m143,(r136 (r137 (.done _))),⟨⟨l143.stable,h.frame,h.saved⟩,l143.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m143,m137,m136,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]

theorem noPrevNo (e : Boundary c p s) (h : At c p s t (c.base+544))
    (in7 : t.regs.get? .x17 = some (x)) (ok : x ≠ 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (noPrevEvents c) u ∧ At c p s u (c.base+552) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x13 = t.regs.get? .x13 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m136 := t
  have l136 : Live c p s m136 136 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex136 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 136 m136) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m137 := advanceRegister c.base 136 m136 .x5 (18446744073709551615#64)
  obtain ⟨h136,l137⟩ := l136.writeReg (j:=137) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex136
  have r136 : Recorded c (event c.base 136) m136 m137 := h136.recorded rfl
  have p137_17 : m137.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m137,m136,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have p137_5 : m137.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m137,m136,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have run137 := (stepBranch (j:=143) (k:=138) e l137 24
    (.Regidx 17) (.Regidx 5) .BEQ (x) (18446744073709551615#64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p137_17)) (reg5 _ _ ((prepare_read (by decide)).trans p137_5))).1
  have test137 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (18446744073709551615#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test137] at run137
  let m138 := proceed c.base 137 m137
  obtain ⟨h137,l138⟩ := l137.fall (j:=138) e rfl run137
  have r137 : Recorded c (event c.base 137) m137 m138 := h137.recorded rfl
  refine ⟨m138,(r136 (r137 (.done _))),⟨⟨l138.stable,h.frame,h.saved⟩,l138.pc,?_⟩,rfl,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m138,m137,m136,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]


theorem noNextYes (e : Boundary c p s) (h : At c p s t (c.base+588))
    (in7 : t.regs.get? .x17 = some (x)) (ok : x = 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (noNextEvents c) u ∧ At c p s u (c.base+616) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x13 = t.regs.get? .x13 := by
  let m147 := t
  have l147 : Live c p s m147 147 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex147 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 147 m147) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m148 := advanceRegister c.base 147 m147 .x5 (18446744073709551615#64)
  obtain ⟨h147,l148⟩ := l147.writeReg (j:=148) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex147
  have r147 : Recorded c (event c.base 147) m147 m148 := h147.recorded rfl
  have p148_17 : m148.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m148,m147,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have p148_5 : m148.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m148,m147,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have run148 := (stepBranch (j:=154) (k:=149) e l148 24
    (.Regidx 17) (.Regidx 5) .BEQ (x) (18446744073709551615#64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p148_17)) (reg5 _ _ ((prepare_read (by decide)).trans p148_5))).1
  have test148 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (18446744073709551615#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test148] at run148
  let m154 := redirect c.base 148 154 m148
  obtain ⟨h148,l154⟩ := l148.taken (j:=154) e run148
  have r148 : Recorded c (event c.base 148) m148 m154 := h148.recorded rfl
  refine ⟨m154,(r147 (r148 (.done _))),⟨⟨l154.stable,h.frame,h.saved⟩,l154.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m154,m148,m147,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]

theorem noNextNo (e : Boundary c p s) (h : At c p s t (c.base+588))
    (in7 : t.regs.get? .x17 = some (x)) (ok : x ≠ 18446744073709551615#64) :
    ∃ u, Segment c.base c.caller t (noNextEvents c) u ∧ At c p s u (c.base+596) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x13 = t.regs.get? .x13 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m147 := t
  have l147 : Live c p s m147 147 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex147 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 147 m147) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m148 := advanceRegister c.base 147 m147 .x5 (18446744073709551615#64)
  obtain ⟨h147,l148⟩ := l147.writeReg (j:=148) e .x5 (18446744073709551615#64) rfl (by decide) rfl ex147
  have r147 : Recorded c (event c.base 147) m147 m148 := h147.recorded rfl
  have p148_17 : m148.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m148,m147,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have p148_5 : m148.regs.get? .x5 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m148,m147,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7,show (7:Word) = 7#64 from rfl]
  have run148 := (stepBranch (j:=154) (k:=149) e l148 24
    (.Regidx 17) (.Regidx 5) .BEQ (x) (18446744073709551615#64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p148_17)) (reg5 _ _ ((prepare_read (by decide)).trans p148_5))).1
  have test148 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (18446744073709551615#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test148] at run148
  let m149 := proceed c.base 148 m148
  obtain ⟨h148,l149⟩ := l148.fall (j:=149) e rfl run148
  have r148 : Recorded c (event c.base 148) m148 m149 := h148.recorded rfl
  refine ⟨m149,(r147 (r148 (.done _))),⟨⟨l149.stable,h.frame,h.saved⟩,l149.pc,?_⟩,rfl,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m149,m148,m147,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]


end Libp2p.MplexFrame.RISCV64
