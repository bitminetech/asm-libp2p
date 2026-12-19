import Proofs.CtlPruneRISCV64Tracking
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

open MplexHeader.RISCV64 (execute_stack_adjust)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
variable {pos i j : Nat}

theorem takeMatch (e : Boundary c p s) (h : Comparing c p s t pos i j)
    (hi : i < c.a.q.count)
    (valid : usable c.a.q)
    (len : (c.a.q.row i).name.length = (fields c.a.q).size.toNat)
    (lt : j < (fields c.a.q).size.toNat)
    (eq : inputByte c.a.q j = rowByte c.a.q i j) :
    ∃ u, Segment c.base c.caller t (matchedEvents c ++ letterEvents c i j ++ sameEvents c) u ∧ Comparing c p s u pos i (j+1) := by
  have jb : j < (c.a.q.row i).name.length := by omega
  have inb := byteBound e.geometry valid lt
  have different := sizeNe (by have := (fields c.a.q).size.isLt;omega) (Nat.ne_of_lt lt)
  have bytes := congrArg (BitVec.setWidth 64) eq
  let initState := t
  have l71 : Live c p s initState 71 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p71_13 : initState.regs.get? .x13 = some (word j) := by
    simp (disch := decide) only [initState,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index,show (7:Word) = 7#64 from rfl]
  have p71_14 : initState.regs.get? .x14 = some ((fields c.a.q).size) := by
    simp (disch := decide) only [initState,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index,show (7:Word) = 7#64 from rfl]
  have run71 := (stepBranch (j:=83) (k:=72) e l71 48
    (.Regidx 13) (.Regidx 14) .BEQ (word j) ((fields c.a.q).size) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p71_13)) (reg14 _ _ ((prepare_read (by decide)).trans p71_14))).1
  have test71 : BehaviourPenalty.RISCV64.branchTaken .BEQ (word j) ((fields c.a.q).size) = false := by
    exact beq_eq_false_iff_ne.mpr different
  rw [test71] at run71
  let m72 := proceed c.base 71 initState
  obtain ⟨h71,l72⟩ := l71.fall (j:=72) e rfl run71
  have r71 : Recorded c (event c.base 71) initState m72 := h71.recorded rfl
  have p72_15 : m72.regs.get? .x15 = some (c.a.cursor (fields c.a.q).start) := by
    simp (disch := decide) only [m72,advance_known,advance_other,store_other,redirected,proceeded,initState,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index]
  have p72_13 : m72.regs.get? .x13 = some (word j) := by
    simp (disch := decide) only [m72,advance_known,advance_other,store_other,redirected,proceeded,initState,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index]
  have ex72 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 72 m72) _ (.Regidx 15) (.Regidx 13) (.Regidx 17) .ADD (c.a.cursor (fields c.a.q).start) (word j)
    (reg15 _ _ ((prepare_read (by decide)).trans p72_15)) (reg13 _ _ ((prepare_read (by decide)).trans p72_13)) (put17 _ _)
  let m73 := advanceRegister c.base 72 m72 .x17 (c.a.cursor (fields c.a.q).start + word j)
  obtain ⟨h72,l73⟩ := l72.writeReg (j:=73) e .x17 (c.a.cursor (fields c.a.q).start + word j) rfl (by decide) rfl ex72
  have r72 : Recorded c (event c.base 72) m72 m73 := h72.recorded rfl
  have p73_17 : m73.regs.get? .x17 = some (c.a.cursor (fields c.a.q).start + word j) := by
    simp (disch := decide) only [m73,m72,initState,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index,show (7:Word) = 7#64 from rfl]
  have b73 : (p.view t).byteAt (c.a.cursor (fields c.a.q).start + word j) = inputByte c.a.q j := by
    rw [cursorMove]; exact h.fresh.payload _ inb
  let m74 := advanceRegister c.base 73 m73 .x17 ((inputByte c.a.q j).setWidth 64)
  obtain ⟨h73,l74⟩ := l73.loadByte17 (j:=74) (ptr:=c.a.cursor (fields c.a.q).start + word j) (a:=c.a.cursor (fields c.a.q).start + word j) (x:=inputByte c.a.q j) e 0 rfl
    (.inr ⟨rfl,(.inl ⟨_,inb,cursorMove c.a _ j⟩)⟩) (by change _ + 0#64 = _; simp) p73_17 b73 rfl
  have r73 : Recorded c (event c.base 73 (some (c.a.cursor (fields c.a.q).start + word j,1))) m73 m74 := by
    apply h73.recorded
    change event c.base 73 ((m73.regs.get? .x17).map fun a => (a+0#64,1)) = _
    rw [p73_17];simp
  have p74_12 : m74.regs.get? .x12 = some (c.a.topic i+32) := by
    simp (disch := decide) only [m74,advance_known,advance_other,store_other,redirected,proceeded,m73,m72,initState,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index]
  have p74_13 : m74.regs.get? .x13 = some (word j) := by
    simp (disch := decide) only [m74,advance_known,advance_other,store_other,redirected,proceeded,m73,m72,initState,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index]
  have ex74 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 74 m74) _ (.Regidx 12) (.Regidx 13) (.Regidx 5) .ADD (c.a.topic i+32) (word j)
    (reg12 _ _ ((prepare_read (by decide)).trans p74_12)) (reg13 _ _ ((prepare_read (by decide)).trans p74_13)) (put5 _ _)
  let m75 := advanceRegister c.base 74 m74 .x5 (c.a.topic i+32+word j)
  obtain ⟨h74,l75⟩ := l74.writeReg (j:=75) e .x5 (c.a.topic i+32+word j) rfl (by decide) rfl ex74
  have r74 : Recorded c (event c.base 74) m74 m75 := h74.recorded rfl
  have p75_5 : m75.regs.get? .x5 = some (c.a.topic i+32+word j) := by
    simp (disch := decide) only [m75,m74,m73,m72,initState,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index,show (7:Word) = 7#64 from rfl]
  have b75 : (p.view t).byteAt (c.a.topic i+32+word j) = rowByte c.a.q i j := by
    exact h.fresh.names i hi j jb
  let m76 := advanceRegister c.base 75 m75 .x5 ((rowByte c.a.q i j).setWidth 64)
  obtain ⟨h75,l76⟩ := l75.loadByte5 (j:=76) (ptr:=c.a.topic i+32+word j) (a:=c.a.topic i+32+word j) (x:=rowByte c.a.q i j) e 0 rfl
    (.inr ⟨rfl,(.inr ⟨i,hi,j,jb,rfl⟩)⟩) (by change _ + 0#64 = _; simp) p75_5 b75 rfl
  have r75 : Recorded c (event c.base 75 (some (c.a.topic i+32+word j,1))) m75 m76 := by
    apply h75.recorded
    change event c.base 75 ((m75.regs.get? .x5).map fun a => (a+0#64,1)) = _
    rw [p75_5];simp
  have p76_17 : m76.regs.get? .x17 = some ((inputByte c.a.q j).setWidth 64) := by
    simp (disch := decide) only [m76,m75,m74,m73,m72,initState,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index,show (7:Word) = 7#64 from rfl]
  have p76_5 : m76.regs.get? .x5 = some ((rowByte c.a.q i j).setWidth 64) := by
    simp (disch := decide) only [m76,m75,m74,m73,m72,initState,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index,show (7:Word) = 7#64 from rfl]
  have run76 := (stepBranch (j:=79) (k:=77) e l76 12
    (.Regidx 17) (.Regidx 5) .BNE ((inputByte c.a.q j).setWidth 64) ((rowByte c.a.q i j).setWidth 64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p76_17)) (reg5 _ _ ((prepare_read (by decide)).trans p76_5))).1
  have test76 : BehaviourPenalty.RISCV64.branchTaken .BNE ((inputByte c.a.q j).setWidth 64) ((rowByte c.a.q i j).setWidth 64) = false := by
    exact bne_eq_false_iff_eq.mpr bytes
  rw [test76] at run76
  let m77 := proceed c.base 76 m76
  obtain ⟨h76,l77⟩ := l76.fall (j:=77) e rfl run76
  have r76 : Recorded c (event c.base 76) m76 m77 := h76.recorded rfl
  have p77_13 : m77.regs.get? .x13 = some (word j) := by
    simp (disch := decide) only [m77,advance_known,advance_other,store_other,redirected,proceeded,m76,m75,m74,m73,m72,initState,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index]
  have ex77 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 77 m77) _ (.Regidx 13) (.Regidx 13) .ADDI (word j) 1
    (reg13 _ _ ((prepare_read (by decide)).trans p77_13)) (put13 _ _)
  let m78 := advanceRegister c.base 77 m77 .x13 (word j + 1)
  obtain ⟨h77,l78⟩ := l77.writeReg (j:=78) e .x13 (word j + 1) rfl (by decide) rfl ex77
  have r77 : Recorded c (event c.base 77) m77 m78 := h77.recorded rfl
  let m71 := redirect c.base 78 71 m78
  obtain ⟨h78,l71⟩ := stepJump (j:=71) e l78 2097124 rfl rfl
  have r78 : Recorded c (event c.base 78) m78 m71 := h78.recorded rfl
  refine ⟨m71,?_,⟨⟨⟨⟨⟨l71.stable,h.frame,h.saved⟩,l71.pc,?_⟩,h.fresh⟩,?_,?_,?_,?_,?_⟩,?_,?_⟩⟩
  · exact (r71 (r72 (r73 (r74 (r75 (r76 (r77 (r78 (.done _)))))))))
  all_goals simp (disch := decide) only [m71,m78,m77,m76,m75,m74,m73,m72,initState,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index,id,cellNext,topicNext,indexStep]

end Libp2p.CtlPrune.RISCV64
