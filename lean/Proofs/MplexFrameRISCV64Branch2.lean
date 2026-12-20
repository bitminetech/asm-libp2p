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

theorem signaledYes (e : Boundary c p s) (h : At c p s t (c.base+304))
    (in5 : t.regs.get? .x15 = some (x)) (ok : 3#64 ≤ x) :
    ∃ u, Segment c.base c.caller t (signaledEvents c) u ∧ At c p s u (c.base+332) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x11 = t.regs.get? .x11 ∧
      u.regs.get? .x13 = t.regs.get? .x13 ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x15 = t.regs.get? .x15 := by
  let m76 := t
  have l76 : Live c p s m76 76 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex76 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 76 m76) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 3
    rfl (put5 _ _)
  let m77 := advanceRegister c.base 76 m76 .x5 (3#64)
  obtain ⟨h76,l77⟩ := l76.writeReg (j:=77) e .x5 (3#64) rfl (by decide) rfl ex76
  have r76 : Recorded c (event c.base 76) m76 m77 := h76.recorded rfl
  have p77_15 : m77.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m77,m76,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p77_5 : m77.regs.get? .x5 = some (3#64) := by
    simp (disch := decide) only [m77,m76,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run77 := (stepBranch (j:=83) (k:=78) e l77 24
    (.Regidx 15) (.Regidx 5) .BGEU (x) (3#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p77_15)) (reg5 _ _ ((prepare_read (by decide)).trans p77_5))).1
  have test77 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (3#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test77] at run77
  let m83 := redirect c.base 77 83 m77
  obtain ⟨h77,l83⟩ := l77.taken (j:=83) e run77
  have r77 : Recorded c (event c.base 77) m77 m83 := h77.recorded rfl
  refine ⟨m83,(r76 (r77 (.done _))),⟨⟨l83.stable,h.frame,h.saved⟩,l83.pc,?_⟩,rfl,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m83,m77,m76,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem signaledNo (e : Boundary c p s) (h : At c p s t (c.base+304))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x < 3#64) :
    ∃ u, Segment c.base c.caller t (signaledEvents c) u ∧ At c p s u (c.base+312) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x11 = t.regs.get? .x11 ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m76 := t
  have l76 : Live c p s m76 76 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex76 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 76 m76) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 3
    rfl (put5 _ _)
  let m77 := advanceRegister c.base 76 m76 .x5 (3#64)
  obtain ⟨h76,l77⟩ := l76.writeReg (j:=77) e .x5 (3#64) rfl (by decide) rfl ex76
  have r76 : Recorded c (event c.base 76) m76 m77 := h76.recorded rfl
  have p77_15 : m77.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m77,m76,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p77_5 : m77.regs.get? .x5 = some (3#64) := by
    simp (disch := decide) only [m77,m76,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run77 := (stepBranch (j:=83) (k:=78) e l77 24
    (.Regidx 15) (.Regidx 5) .BGEU (x) (3#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p77_15)) (reg5 _ _ ((prepare_read (by decide)).trans p77_5))).1
  have test77 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (3#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test77] at run77
  let m78 := proceed c.base 77 m77
  obtain ⟨h77,l78⟩ := l77.fall (j:=78) e rfl run77
  have r77 : Recorded c (event c.base 77) m77 m78 := h77.recorded rfl
  refine ⟨m78,(r76 (r77 (.done _))),⟨⟨l78.stable,h.frame,h.saved⟩,l78.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m78,m77,m76,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


theorem hasDataYes (e : Boundary c p s) (h : At c p s t (c.base+316))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (hasDataEvents c) u ∧ At c p s u (c.base+736) ∧
      (view p u) = (view p t) := by
  let m79 := t
  have l79 : Live c p s m79 79 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p79_16 : m79.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m79,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run79 := (stepBranch (j:=184) (k:=80) e l79 420
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p79_16)) rfl).1
  have test79 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test79] at run79
  let m184 := redirect c.base 79 184 m79
  obtain ⟨h79,l184⟩ := l79.taken (j:=184) e run79
  have r79 : Recorded c (event c.base 79) m79 m184 := h79.recorded rfl
  refine ⟨m184,(r79 (.done _)),⟨⟨l184.stable,h.frame,h.saved⟩,l184.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m184,m79,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem hasDataNo (e : Boundary c p s) (h : At c p s t (c.base+316))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (hasDataEvents c) u ∧ At c p s u (c.base+320) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m79 := t
  have l79 : Live c p s m79 79 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p79_16 : m79.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m79,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run79 := (stepBranch (j:=184) (k:=80) e l79 420
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p79_16)) rfl).1
  have test79 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test79] at run79
  let m80 := proceed c.base 79 m79
  obtain ⟨h79,l80⟩ := l79.fall (j:=80) e rfl run79
  have r79 : Recorded c (event c.base 79) m79 m80 := h79.recorded rfl
  refine ⟨m80,(r79 (.done _)),⟨⟨l80.stable,h.frame,h.saved⟩,l80.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m80,m79,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem afterDataYes (e : Boundary c p s) (h : At c p s t (c.base+328)) :
    ∃ u, Segment c.base c.caller t (afterDataEvents c) u ∧ At c p s u (c.base+736) ∧
      (view p u) = (view p t) := by
  let m82 := t
  have l82 : Live c p s m82 82 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m184 := redirect c.base 82 184 m82
  obtain ⟨h82,l184⟩ := stepJump (j:=184) e l82 408 rfl rfl
  have r82 : Recorded c (event c.base 82) m82 m184 := h82.recorded rfl
  refine ⟨m184,(r82 (.done _)),⟨⟨l184.stable,h.frame,h.saved⟩,l184.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m184,m82,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem isResetYes (e : Boundary c p s) (h : At c p s t (c.base+332))
    (in5 : t.regs.get? .x15 = some (x)) (ok : 5#64 ≤ x) :
    ∃ u, Segment c.base c.caller t (isResetEvents c) u ∧ At c p s u (c.base+348) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x11 = t.regs.get? .x11 ∧
      u.regs.get? .x13 = t.regs.get? .x13 ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m83 := t
  have l83 : Live c p s m83 83 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex83 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 83 m83) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 5
    rfl (put5 _ _)
  let m84 := advanceRegister c.base 83 m83 .x5 (5#64)
  obtain ⟨h83,l84⟩ := l83.writeReg (j:=84) e .x5 (5#64) rfl (by decide) rfl ex83
  have r83 : Recorded c (event c.base 83) m83 m84 := h83.recorded rfl
  have p84_15 : m84.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m84,m83,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p84_5 : m84.regs.get? .x5 = some (5#64) := by
    simp (disch := decide) only [m84,m83,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run84 := (stepBranch (j:=87) (k:=85) e l84 12
    (.Regidx 15) (.Regidx 5) .BGEU (x) (5#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p84_15)) (reg5 _ _ ((prepare_read (by decide)).trans p84_5))).1
  have test84 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (5#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test84] at run84
  let m87 := redirect c.base 84 87 m84
  obtain ⟨h84,l87⟩ := l84.taken (j:=87) e run84
  have r84 : Recorded c (event c.base 84) m84 m87 := h84.recorded rfl
  refine ⟨m87,(r83 (r84 (.done _))),⟨⟨l87.stable,h.frame,h.saved⟩,l87.pc,?_⟩,rfl,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m87,m84,m83,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem isResetNo (e : Boundary c p s) (h : At c p s t (c.base+332))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x < 5#64) :
    ∃ u, Segment c.base c.caller t (isResetEvents c) u ∧ At c p s u (c.base+340) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x11 = t.regs.get? .x11 ∧
      u.regs.get? .x13 = t.regs.get? .x13 ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m83 := t
  have l83 : Live c p s m83 83 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex83 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 83 m83) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 5
    rfl (put5 _ _)
  let m84 := advanceRegister c.base 83 m83 .x5 (5#64)
  obtain ⟨h83,l84⟩ := l83.writeReg (j:=84) e .x5 (5#64) rfl (by decide) rfl ex83
  have r83 : Recorded c (event c.base 83) m83 m84 := h83.recorded rfl
  have p84_15 : m84.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m84,m83,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p84_5 : m84.regs.get? .x5 = some (5#64) := by
    simp (disch := decide) only [m84,m83,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run84 := (stepBranch (j:=87) (k:=85) e l84 12
    (.Regidx 15) (.Regidx 5) .BGEU (x) (5#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p84_15)) (reg5 _ _ ((prepare_read (by decide)).trans p84_5))).1
  have test84 : BehaviourPenalty.RISCV64.branchTaken .BGEU (x) (5#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt,BitVec.le_def,BitVec.lt_def] at ok ⊢ <;> omega
  rw [test84] at run84
  let m85 := proceed c.base 84 m84
  obtain ⟨h84,l85⟩ := l84.fall (j:=85) e rfl run84
  have r84 : Recorded c (event c.base 84) m84 m85 := h84.recorded rfl
  refine ⟨m85,(r83 (r84 (.done _))),⟨⟨l85.stable,h.frame,h.saved⟩,l85.pc,?_⟩,rfl,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m85,m84,m83,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


theorem afterFinYes (e : Boundary c p s) (h : At c p s t (c.base+344)) :
    ∃ u, Segment c.base c.caller t (afterFinEvents c) u ∧ At c p s u (c.base+352) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x11 = t.regs.get? .x11 ∧
      u.regs.get? .x13 = t.regs.get? .x13 ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x16 = t.regs.get? .x16 := by
  let m86 := t
  have l86 : Live c p s m86 86 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m88 := redirect c.base 86 88 m86
  obtain ⟨h86,l88⟩ := stepJump (j:=88) e l86 8 rfl rfl
  have r86 : Recorded c (event c.base 86) m86 m88 := h86.recorded rfl
  refine ⟨m88,(r86 (.done _)),⟨⟨l88.stable,h.frame,h.saved⟩,l88.pc,?_⟩,rfl,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m88,m86,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem deferSignalYes (e : Boundary c p s) (h : At c p s t (c.base+360))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (deferSignalEvents c) u ∧ At c p s u (c.base+736) ∧
      (view p u) = (view p t) := by
  let m90 := t
  have l90 : Live c p s m90 90 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p90_16 : m90.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m90,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run90 := (stepBranch (j:=184) (k:=91) e l90 376
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p90_16)) rfl).1
  have test90 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test90] at run90
  let m184 := redirect c.base 90 184 m90
  obtain ⟨h90,l184⟩ := l90.taken (j:=184) e run90
  have r90 : Recorded c (event c.base 90) m90 m184 := h90.recorded rfl
  refine ⟨m184,(r90 (.done _)),⟨⟨l184.stable,h.frame,h.saved⟩,l184.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m184,m90,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem deferSignalNo (e : Boundary c p s) (h : At c p s t (c.base+360))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 0#64) :
    ∃ u, Segment c.base c.caller t (deferSignalEvents c) u ∧ At c p s u (c.base+364) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧
      u.regs.get? .x13 = t.regs.get? .x13 ∧
      u.regs.get? .x14 = t.regs.get? .x14 := by
  let m90 := t
  have l90 : Live c p s m90 90 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p90_16 : m90.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m90,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run90 := (stepBranch (j:=184) (k:=91) e l90 376
    (.Regidx 16) (.Regidx 0) .BNE (x) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p90_16)) rfl).1
  have test90 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test90] at run90
  let m91 := proceed c.base 90 m90
  obtain ⟨h90,l91⟩ := l90.fall (j:=91) e rfl run90
  have r90 : Recorded c (event c.base 90) m90 m91 := h90.recorded rfl
  refine ⟨m91,(r90 (.done _)),⟨⟨l91.stable,h.frame,h.saved⟩,l91.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m91,m90,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


end Libp2p.MplexFrame.RISCV64
