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

theorem noLengthYes (e : Boundary c p s) (h : At c p s t (c.base+808))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (noLengthEvents c) u ∧ At c p s u (c.base+1000) ∧
      (view p u) = (view p t) := by
  let m202 := t
  have l202 : Live c p s m202 202 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p202_16 : m202.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m202,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run202 := (stepBranch (j:=250) (k:=203) e l202 192
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p202_16)) rfl).1
  have test202 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test202] at run202
  let m250 := redirect c.base 202 250 m202
  obtain ⟨h202,l250⟩ := l202.taken (j:=250) e run202
  have r202 : Recorded c (event c.base 202) m202 m250 := h202.recorded rfl
  refine ⟨m250,(r202 (.done _)),⟨⟨l250.stable,h.frame,h.saved⟩,l250.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m250,m202,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem noLengthNo (e : Boundary c p s) (h : At c p s t (c.base+808))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (noLengthEvents c) u ∧ At c p s u (c.base+812) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m202 := t
  have l202 : Live c p s m202 202 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p202_16 : m202.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m202,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run202 := (stepBranch (j:=250) (k:=203) e l202 192
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p202_16)) rfl).1
  have test202 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test202] at run202
  let m203 := proceed c.base 202 m202
  obtain ⟨h202,l203⟩ := l202.fall (j:=203) e rfl run202
  have r202 : Recorded c (event c.base 202) m202 m203 := h202.recorded rfl
  refine ⟨m203,(r202 (.done _)),⟨⟨l203.stable,h.frame,h.saved⟩,l203.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m203,m202,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem afterAbsentYes (e : Boundary c p s) (h : At c p s t (c.base+820)) :
    ∃ u, Segment c.base c.caller t (afterAbsentEvents c) u ∧ At c p s u (c.base+1000) ∧
      (view p u) = (view p t) := by
  let m205 := t
  have l205 : Live c p s m205 205 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m250 := redirect c.base 205 250 m205
  obtain ⟨h205,l250⟩ := stepJump (j:=250) e l205 180 rfl rfl
  have r205 : Recorded c (event c.base 205) m205 m250 := h205.recorded rfl
  refine ⟨m250,(r205 (.done _)),⟨⟨l250.stable,h.frame,h.saved⟩,l250.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m250,m205,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem noSynYes (e : Boundary c p s) (h : At c p s t (c.base+832))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (noSynEvents c) u ∧ At c p s u (c.base+1000) ∧
      (view p u) = (view p t) := by
  let m208 := t
  have l208 : Live c p s m208 208 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p208_16 : m208.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m208,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run208 := (stepBranch (j:=250) (k:=209) e l208 168
    (.Regidx 16) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p208_16)) rfl).1
  have test208 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test208] at run208
  let m250 := redirect c.base 208 250 m208
  obtain ⟨h208,l250⟩ := l208.taken (j:=250) e run208
  have r208 : Recorded c (event c.base 208) m208 m250 := h208.recorded rfl
  refine ⟨m250,(r208 (.done _)),⟨⟨l250.stable,h.frame,h.saved⟩,l250.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m250,m208,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem noSynNo (e : Boundary c p s) (h : At c p s t (c.base+832))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (noSynEvents c) u ∧ At c p s u (c.base+836) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 := by
  let m208 := t
  have l208 : Live c p s m208 208 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p208_16 : m208.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m208,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run208 := (stepBranch (j:=250) (k:=209) e l208 168
    (.Regidx 16) (.Regidx 0) .BEQ (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p208_16)) rfl).1
  have test208 : BehaviourPenalty.RISCV64.branchTaken .BEQ (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test208] at run208
  let m209 := proceed c.base 208 m208
  obtain ⟨h208,l209⟩ := l208.fall (j:=209) e rfl run208
  have r208 : Recorded c (event c.base 208) m208 m209 := h208.recorded rfl
  refine ⟨m209,(r208 (.done _)),⟨⟨l209.stable,h.frame,h.saved⟩,l209.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m209,m208,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem fullYes (e : Boundary c p s) (h : At c p s t (c.base+840))
    (in6 : t.regs.get? .x16 = some (x)) (ok : 4#64 ≤ x) :
    ∃ u, Segment c.base c.caller t (fullEvents c) u ∧ At c p s u (c.base+1000) ∧
      (view p u) = (view p t) := by
  let m210 := t
  have l210 : Live c p s m210 210 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex210 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 210 m210) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4
    rfl (put5 _ _)
  let m211 := advanceRegister c.base 210 m210 .x5 (4#64)
  obtain ⟨h210,l211⟩ := l210.writeReg (j:=211) e .x5 (4#64) rfl (by decide) rfl ex210
  have r210 : Recorded c (event c.base 210) m210 m211 := h210.recorded rfl
  have p211_16 : m211.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m211,m210,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p211_5 : m211.regs.get? .x5 = some (4#64) := by
    simp (disch := decide) only [m211,m210,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run211 := (stepBranch (j:=250) (k:=212) e l211 156
    (.Regidx 16) (.Regidx 5) .BGEU (x) (4#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p211_16)) (reg5 _ _ ((prepare_read (by decide)).trans p211_5))).1
  have test211 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (4#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test211] at run211
  let m250 := redirect c.base 211 250 m211
  obtain ⟨h211,l250⟩ := l211.taken (j:=250) e run211
  have r211 : Recorded c (event c.base 211) m211 m250 := h211.recorded rfl
  refine ⟨m250,(r210 (r211 (.done _))),⟨⟨l250.stable,h.frame,h.saved⟩,l250.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m250,m211,m210,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem fullNo (e : Boundary c p s) (h : At c p s t (c.base+840))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x < 4#64) :
    ∃ u, Segment c.base c.caller t (fullEvents c) u ∧ At c p s u (c.base+848) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m210 := t
  have l210 : Live c p s m210 210 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex210 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 210 m210) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4
    rfl (put5 _ _)
  let m211 := advanceRegister c.base 210 m210 .x5 (4#64)
  obtain ⟨h210,l211⟩ := l210.writeReg (j:=211) e .x5 (4#64) rfl (by decide) rfl ex210
  have r210 : Recorded c (event c.base 210) m210 m211 := h210.recorded rfl
  have p211_16 : m211.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m211,m210,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p211_5 : m211.regs.get? .x5 = some (4#64) := by
    simp (disch := decide) only [m211,m210,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run211 := (stepBranch (j:=250) (k:=212) e l211 156
    (.Regidx 16) (.Regidx 5) .BGEU (x) (4#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p211_16)) (reg5 _ _ ((prepare_read (by decide)).trans p211_5))).1
  have test211 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (4#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test211] at run211
  let m212 := proceed c.base 211 m211
  obtain ⟨h211,l212⟩ := l211.fall (j:=212) e rfl run211
  have r211 : Recorded c (event c.base 211) m211 m212 := h211.recorded rfl
  refine ⟨m212,(r210 (r211 (.done _))),⟨⟨l212.stable,h.frame,h.saved⟩,l212.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m212,m211,m210,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


end Libp2p.YamuxFrame.RISCV64
