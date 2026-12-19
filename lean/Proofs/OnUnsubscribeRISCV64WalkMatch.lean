import Proofs.OnUnsubscribeRISCV64Tracking
noncomputable section

namespace Libp2p.OnUnsubscribe.RISCV64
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
variable {i j : Nat}

theorem takeMatch (e : Boundary c p s) (h : Comparing c p s t i j)
    (hi : i < c.a.q.count)
    (used : (c.a.q.topic i).used ≠ 0#64)
    (len : (c.a.q.topic i).name.length = c.a.q.name.length)
    (lt : j < c.a.q.name.length)
    (eq : inputByte c.a.q j = rowByte c.a.q i j) :
    ∃ u, Segment c.base c.caller t (matchedEvents c ++ letterEvents c i j ++ sameEvents c) u ∧ Comparing c p s u i (j+1) := by
  have jb : j < (c.a.q.topic i).name.length := by omega
  have inb := lt
  have different := wordNe (by have := e.geometry.input;omega) (by have := e.geometry.input;omega) (Nat.ne_of_lt lt)
  have bytes := congrArg (BitVec.setWidth 64) eq
  let initialState := t
  have l17 : Live c p s initialState 17 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p17_13 : initialState.regs.get? .x13 = some (word j) := by
    simp (disch := decide) only [initialState,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index,show (7:Word) = 7#64 from rfl]
  have p17_14 : initialState.regs.get? .x14 = some (word c.a.q.name.length) := by
    simp (disch := decide) only [initialState,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index,show (7:Word) = 7#64 from rfl]
  have run17 := (stepBranch (j:=29) (k:=18) e l17 48
    (.Regidx 13) (.Regidx 14) .BEQ (word j) (word c.a.q.name.length) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p17_13)) (reg14 _ _ ((prepare_read (by decide)).trans p17_14))).1
  have test17 : BehaviourPenalty.RISCV64.branchTaken .BEQ (word j) (word c.a.q.name.length) = false := by
    exact beq_eq_false_iff_ne.mpr different
  rw [test17] at run17
  let m18 := proceed c.base 17 initialState
  obtain ⟨h17,l18⟩ := l17.fall (j:=18) e rfl run17
  have r17 : Recorded c (event c.base 17) initialState m18 := h17.recorded rfl
  have p18_15 : m18.regs.get? .x15 = some (c.a.source) := by
    simp (disch := decide) only [m18,advance_known,advance_other,store_other,redirected,proceeded,initialState,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index]
  have p18_13 : m18.regs.get? .x13 = some (word j) := by
    simp (disch := decide) only [m18,advance_known,advance_other,store_other,redirected,proceeded,initialState,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index]
  have ex18 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 18 m18) _ (.Regidx 15) (.Regidx 13) (.Regidx 17) .ADD (c.a.source) (word j)
    (reg15 _ _ ((prepare_read (by decide)).trans p18_15)) (reg13 _ _ ((prepare_read (by decide)).trans p18_13)) (put17 _ _)
  let m19 := advanceRegister c.base 18 m18 .x17 (c.a.cursor j)
  obtain ⟨h18,l19⟩ := l18.writeReg (j:=19) e .x17 (c.a.cursor j) rfl (by decide) rfl ex18
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  have p19_17 : m19.regs.get? .x17 = some (c.a.cursor j) := by
    simp (disch := decide) only [m19,m18,initialState,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index,show (7:Word) = 7#64 from rfl]
  have b19 : (p.view t).byteAt (c.a.cursor j) = inputByte c.a.q j := by
    exact h.fresh.payload j inb
  let m20 := advanceRegister c.base 19 m19 .x17 ((inputByte c.a.q j).setWidth 64)
  obtain ⟨h19,l20⟩ := l19.loadByte17 (j:=20) (ptr:=c.a.cursor j) (a:=c.a.cursor j) (x:=inputByte c.a.q j) e 0 rfl
    (.inr ⟨rfl,(.inl ⟨j,inb,rfl⟩)⟩) (by change _ + 0#64 = _; simp) p19_17 b19 rfl
  have r19 : Recorded c (event c.base 19 (some (c.a.cursor j,1))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x17).map fun a => (a+0#64,1)) = _
    rw [p19_17];simp
  have p20_12 : m20.regs.get? .x12 = some (c.a.topic i+32) := by
    simp (disch := decide) only [m20,advance_known,advance_other,store_other,redirected,proceeded,m19,m18,initialState,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index]
  have p20_13 : m20.regs.get? .x13 = some (word j) := by
    simp (disch := decide) only [m20,advance_known,advance_other,store_other,redirected,proceeded,m19,m18,initialState,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index]
  have ex20 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 20 m20) _ (.Regidx 12) (.Regidx 13) (.Regidx 5) .ADD (c.a.topic i+32) (word j)
    (reg12 _ _ ((prepare_read (by decide)).trans p20_12)) (reg13 _ _ ((prepare_read (by decide)).trans p20_13)) (put5 _ _)
  let m21 := advanceRegister c.base 20 m20 .x5 (c.a.topic i+32+word j)
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x5 (c.a.topic i+32+word j) rfl (by decide) rfl ex20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  have p21_5 : m21.regs.get? .x5 = some (c.a.topic i+32+word j) := by
    simp (disch := decide) only [m21,m20,m19,m18,initialState,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index,show (7:Word) = 7#64 from rfl]
  have b21 : (p.view t).byteAt (c.a.topic i+32+word j) = rowByte c.a.q i j := by
    exact h.fresh.names i hi used j jb
  let m22 := advanceRegister c.base 21 m21 .x5 ((rowByte c.a.q i j).setWidth 64)
  obtain ⟨h21,l22⟩ := l21.loadByte5 (j:=22) (ptr:=c.a.topic i+32+word j) (a:=c.a.topic i+32+word j) (x:=rowByte c.a.q i j) e 0 rfl
    (.inr ⟨rfl,(.inr ⟨i,hi,j,jb,rfl⟩)⟩) (by change _ + 0#64 = _; simp) p21_5 b21 rfl
  have r21 : Recorded c (event c.base 21 (some (c.a.topic i+32+word j,1))) m21 m22 := by
    apply h21.recorded
    change event c.base 21 ((m21.regs.get? .x5).map fun a => (a+0#64,1)) = _
    rw [p21_5];simp
  have p22_17 : m22.regs.get? .x17 = some ((inputByte c.a.q j).setWidth 64) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,initialState,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index,show (7:Word) = 7#64 from rfl]
  have p22_5 : m22.regs.get? .x5 = some ((rowByte c.a.q i j).setWidth 64) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,initialState,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index,show (7:Word) = 7#64 from rfl]
  have run22 := (stepBranch (j:=25) (k:=23) e l22 12
    (.Regidx 17) (.Regidx 5) .BNE ((inputByte c.a.q j).setWidth 64) ((rowByte c.a.q i j).setWidth 64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p22_17)) (reg5 _ _ ((prepare_read (by decide)).trans p22_5))).1
  have test22 : BehaviourPenalty.RISCV64.branchTaken .BNE ((inputByte c.a.q j).setWidth 64) ((rowByte c.a.q i j).setWidth 64) = false := by
    exact bne_eq_false_iff_eq.mpr bytes
  rw [test22] at run22
  let m23 := proceed c.base 22 m22
  obtain ⟨h22,l23⟩ := l22.fall (j:=23) e rfl run22
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl
  have p23_13 : m23.regs.get? .x13 = some (word j) := by
    simp (disch := decide) only [m23,advance_known,advance_other,store_other,redirected,proceeded,m22,m21,m20,m19,m18,initialState,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index]
  have ex23 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 23 m23) _ (.Regidx 13) (.Regidx 13) .ADDI (word j) 1
    (reg13 _ _ ((prepare_read (by decide)).trans p23_13)) (put13 _ _)
  let m24 := advanceRegister c.base 23 m23 .x13 (word j + 1)
  obtain ⟨h23,l24⟩ := l23.writeReg (j:=24) e .x13 (word j + 1) rfl (by decide) rfl ex23
  have r23 : Recorded c (event c.base 23) m23 m24 := h23.recorded rfl
  let m17 := redirect c.base 24 17 m24
  obtain ⟨h24,l17⟩ := stepJump (j:=17) e l24 2097124 rfl rfl
  have r24 : Recorded c (event c.base 24) m24 m17 := h24.recorded rfl
  refine ⟨m17,?_,⟨⟨⟨⟨⟨l17.stable,h.frame,h.saved⟩,l17.pc,?_⟩,h.fresh,h.untouched⟩,?_,?_,?_,?_,?_⟩,?_,?_⟩⟩
  · exact (r17 (r18 (r19 (r20 (r21 (r22 (r23 (r24 (.done _)))))))))
  all_goals simp (disch := decide) only [m17,m24,m23,m22,m21,m20,m19,m18,initialState,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index,id,topicNext,indexStep]

end Libp2p.OnUnsubscribe.RISCV64
