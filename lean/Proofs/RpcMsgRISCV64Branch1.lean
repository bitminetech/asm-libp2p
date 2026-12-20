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

theorem topicDoneYes (e : Boundary c p s) (h : At c p s t (c.base+236)) :
    ∃ u, Segment c.base c.caller t (topicDoneEvents c) u ∧ At c p s u (c.base+108) ∧
      (view p u) = (view p t) := by
  let m59 := t
  have l59 : Live c p s m59 59 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m27 := redirect c.base 59 27 m59
  obtain ⟨h59,l27⟩ := stepJump (j:=27) e l59 2097024 rfl rfl
  have r59 : Recorded c (event c.base 59) m59 m27 := h59.recorded rfl
  refine ⟨m27,(r59 (.done _)),⟨⟨l27.stable,h.frame,h.saved⟩,l27.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m27,m59,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem signingYes (e : Boundary c p s) (h : At c p s t (c.base+240))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x ≠ 2#64) :
    ∃ u, Segment c.base c.caller t (signingEvents c) u ∧ At c p s u (c.base+276) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x15 = t.regs.get? .x15 := by
  let m60 := t
  have l60 : Live c p s m60 60 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex60 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 60 m60) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m61 := advanceRegister c.base 60 m60 .x5 (2#64)
  obtain ⟨h60,l61⟩ := l60.writeReg (j:=61) e .x5 (2#64) rfl (by decide) rfl ex60
  have r60 : Recorded c (event c.base 60) m60 m61 := h60.recorded rfl
  have p61_15 : m61.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p61_5 : m61.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run61 := (stepBranch (j:=69) (k:=62) e l61 32
    (.Regidx 15) (.Regidx 5) .BNE (x) (2#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p61_15)) (reg5 _ _ ((prepare_read (by decide)).trans p61_5))).1
  have test61 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (2#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test61] at run61
  let m69 := redirect c.base 61 69 m61
  obtain ⟨h61,l69⟩ := l61.taken (j:=69) e run61
  have r61 : Recorded c (event c.base 61) m61 m69 := h61.recorded rfl
  refine ⟨m69,(r60 (r61 (.done _))),⟨⟨l69.stable,h.frame,h.saved⟩,l69.pc,?_⟩,rfl,?_⟩
  all_goals simp (disch := decide) only [m69,m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]

theorem signingNo (e : Boundary c p s) (h : At c p s t (c.base+240))
    (in5 : t.regs.get? .x15 = some (x)) (ok : x = 2#64) :
    ∃ u, Segment c.base c.caller t (signingEvents c) u ∧ At c p s u (c.base+248) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x16 = t.regs.get? .x16 ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m60 := t
  have l60 : Live c p s m60 60 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex60 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 60 m60) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m61 := advanceRegister c.base 60 m60 .x5 (2#64)
  obtain ⟨h60,l61⟩ := l60.writeReg (j:=61) e .x5 (2#64) rfl (by decide) rfl ex60
  have r60 : Recorded c (event c.base 60) m60 m61 := h60.recorded rfl
  have p61_15 : m61.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have p61_5 : m61.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5,show (7:Word) = 7#64 from rfl]
  have run61 := (stepBranch (j:=69) (k:=62) e l61 32
    (.Regidx 15) (.Regidx 5) .BNE (x) (2#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p61_15)) (reg5 _ _ ((prepare_read (by decide)).trans p61_5))).1
  have test61 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (2#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test61] at run61
  let m62 := proceed c.base 61 m61
  obtain ⟨h61,l62⟩ := l61.fall (j:=62) e rfl run61
  have r61 : Recorded c (event c.base 61) m61 m62 := h61.recorded rfl
  refine ⟨m62,(r60 (r61 (.done _))),⟨⟨l62.stable,h.frame,h.saved⟩,l62.pc,?_⟩,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m62,m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


theorem wrongDataYes (e : Boundary c p s) (h : At c p s t (c.base+248))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x ≠ 2#64) :
    ∃ u, Segment c.base c.caller t (wrongDataEvents c) u ∧ At c p s u (c.base+108) ∧
      (view p u) = (view p t) := by
  let m62 := t
  have l62 : Live c p s m62 62 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex62 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 62 m62) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m63 := advanceRegister c.base 62 m62 .x5 (2#64)
  obtain ⟨h62,l63⟩ := l62.writeReg (j:=63) e .x5 (2#64) rfl (by decide) rfl ex62
  have r62 : Recorded c (event c.base 62) m62 m63 := h62.recorded rfl
  have p63_16 : m63.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m63,m62,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p63_5 : m63.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m63,m62,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run63 := (stepBranch (j:=27) (k:=64) e l63 8048
    (.Regidx 16) (.Regidx 5) .BNE (x) (2#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p63_16)) (reg5 _ _ ((prepare_read (by decide)).trans p63_5))).1
  have test63 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (2#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test63] at run63
  let m27 := redirect c.base 63 27 m63
  obtain ⟨h63,l27⟩ := l63.taken (j:=27) e run63
  have r63 : Recorded c (event c.base 63) m63 m27 := h63.recorded rfl
  refine ⟨m27,(r62 (r63 (.done _))),⟨⟨l27.stable,h.frame,h.saved⟩,l27.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m27,m63,m62,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]

theorem wrongDataNo (e : Boundary c p s) (h : At c p s t (c.base+248))
    (in6 : t.regs.get? .x16 = some (x)) (ok : x = 2#64) :
    ∃ u, Segment c.base c.caller t (wrongDataEvents c) u ∧ At c p s u (c.base+256) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = t.regs.get? .x14 ∧
      u.regs.get? .x17 = t.regs.get? .x17 := by
  let m62 := t
  have l62 : Live c p s m62 62 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex62 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 62 m62) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m63 := advanceRegister c.base 62 m62 .x5 (2#64)
  obtain ⟨h62,l63⟩ := l62.writeReg (j:=63) e .x5 (2#64) rfl (by decide) rfl ex62
  have r62 : Recorded c (event c.base 62) m62 m63 := h62.recorded rfl
  have p63_16 : m63.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m63,m62,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have p63_5 : m63.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m63,m62,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6,show (7:Word) = 7#64 from rfl]
  have run63 := (stepBranch (j:=27) (k:=64) e l63 8048
    (.Regidx 16) (.Regidx 5) .BNE (x) (2#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p63_16)) (reg5 _ _ ((prepare_read (by decide)).trans p63_5))).1
  have test63 : BehaviourPenalty.RISCV64.branchTaken .BNE (x) (2#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,ok]
  rw [test63] at run63
  let m64 := proceed c.base 63 m63
  obtain ⟨h63,l64⟩ := l63.fall (j:=64) e rfl run63
  have r63 : Recorded c (event c.base 63) m63 m64 := h63.recorded rfl
  refine ⟨m64,(r62 (r63 (.done _))),⟨⟨l64.stable,h.frame,h.saved⟩,l64.pc,?_⟩,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [m64,m63,m62,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem dataDoneYes (e : Boundary c p s) (h : At c p s t (c.base+272)) :
    ∃ u, Segment c.base c.caller t (dataDoneEvents c) u ∧ At c p s u (c.base+108) ∧
      (view p u) = (view p t) := by
  let m68 := t
  have l68 : Live c p s m68 68 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m27 := redirect c.base 68 27 m68
  obtain ⟨h68,l27⟩ := stepJump (j:=27) e l68 2096988 rfl rfl
  have r68 : Recorded c (event c.base 68) m68 m27 := h68.recorded rfl
  refine ⟨m27,(r68 (.done _)),⟨⟨l27.stable,h.frame,h.saved⟩,l27.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m27,m68,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.RpcMsg.RISCV64
