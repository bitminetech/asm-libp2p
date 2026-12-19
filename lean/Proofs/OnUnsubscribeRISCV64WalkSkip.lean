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

theorem takeSkip (e : Boundary c p s) (h : Tracking c p s t i (c.base+100))
    (hi : i < c.a.q.count) :
    ∃ u, Segment c.base c.caller t (skipEvents c) u ∧ Tracking c p s u (i+1) (c.base+40) := by
  let m25 := t
  have l25 : Live c p s m25 25 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p25_10 : m25.regs.get? .x10 = some (word i) := by
    simp (disch := decide) only [m25,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count]
  have ex25 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 25 m25) _ (.Regidx 10) (.Regidx 10) .ADDI (word i) 1
    (reg10 _ _ ((prepare_read (by decide)).trans p25_10)) (put10 _ _)
  let m26 := advanceRegister c.base 25 m25 .x10 (word i + 1)
  obtain ⟨h25,l26⟩ := l25.writeReg (j:=26) e .x10 (word i + 1) rfl (by decide) rfl ex25
  have r25 : Recorded c (event c.base 25) m25 m26 := h25.recorded rfl
  have p26_11 : m26.regs.get? .x11 = some (c.a.topic i) := by
    simp (disch := decide) only [m26,advance_known,advance_other,store_other,redirected,proceeded,m25,h.stack,h.cell,h.topic,h.size,h.src,h.count]
  have ex26 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 26 m26) _ (.Regidx 11) (.Regidx 11) .ADDI (c.a.topic i) 456
    (reg11 _ _ ((prepare_read (by decide)).trans p26_11)) (put11 _ _)
  let m27 := advanceRegister c.base 26 m26 .x11 (c.a.topic i + 456)
  obtain ⟨h26,l27⟩ := l26.writeReg (j:=27) e .x11 (c.a.topic i + 456) rfl (by decide) rfl ex26
  have r26 : Recorded c (event c.base 26) m26 m27 := h26.recorded rfl
  have p27_16 : m27.regs.get? .x16 = some (word (c.a.q.count - i)) := by
    simp (disch := decide) only [m27,advance_known,advance_other,store_other,redirected,proceeded,m26,m25,h.stack,h.cell,h.topic,h.size,h.src,h.count]
  have ex27 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 27 m27) _ (.Regidx 16) (.Regidx 16) .ADDI (word (c.a.q.count - i)) 4095
    (reg16 _ _ ((prepare_read (by decide)).trans p27_16)) (put16 _ _)
  have dec : BehaviourPenalty.RISCV64.immediateResult .ADDI (word (c.a.q.count - i)) 4095 =
      word (c.a.q.count - i) - 1 := by rw [BitVec.sub_eq_add_neg]; rfl
  rw [dec] at ex27
  let m28 := advanceRegister c.base 27 m27 .x16 (word (c.a.q.count - i) - 1)
  obtain ⟨h27,l28⟩ := l27.writeReg (j:=28) e .x16 (word (c.a.q.count - i) - 1) rfl (by decide) rfl ex27
  have r27 : Recorded c (event c.base 27) m27 m28 := h27.recorded rfl
  let m10 := redirect c.base 28 10 m28
  obtain ⟨h28,l10⟩ := stepJump (j:=10) e l28 2097080 rfl rfl
  have r28 : Recorded c (event c.base 28) m28 m10 := h28.recorded rfl
  refine ⟨m10,?_,⟨⟨⟨⟨l10.stable,h.frame,h.saved⟩,l10.pc,?_⟩,h.fresh,h.untouched⟩,?_,?_,?_,?_,?_⟩⟩
  · exact (r25 (r26 (r27 (r28 (.done _)))))
  all_goals simp (disch := decide) only [m10,m28,m27,m26,m25,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,id,topicNext,indexStep,countStep c.a.q hi]

end Libp2p.OnUnsubscribe.RISCV64
