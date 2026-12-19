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

theorem takeLaunch (e : Boundary c p s) (h : Starting c p s t)
     :
    ∃ u, Segment c.base c.caller t (startEvents c) u ∧ Tracking c p s u 0 (c.base+40) := by
  let m4 := t
  have l4 : Live c p s m4 4 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p4_10 : m4.regs.get? .x10 = some (c.a.input) := by
    simp (disch := decide) only [m4,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.eventPtr,h.statePtr]
  have ok4 : c.access (c.a.input+16) 8 := (.inl ⟨rfl,(.inr (.inl rfl))⟩)
  have value4 : loadWord p m4 (c.a.input+16) = word c.a.q.name.length := by
    rw [readView]; exact h.fresh.size
  let m5 := advanceRegister c.base 4 m4 .x14 (word c.a.q.name.length)
  obtain ⟨h4,l5⟩ := l4.load (j:=5) (ptr:=c.a.input) (a:=c.a.input+16) (word:=word c.a.q.name.length) e
    (.Regidx 10) (.Regidx 14) 16 .x14 id rfl ok4 (e.readAligned _ _ ok4) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p4_10)) value4 put14 rfl (by decide) rfl
  have r4 : Recorded c (event c.base 4 (some (c.a.input+16,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x10).map fun a => (a+16#64,8)) = _
    rw [p4_10]; rfl
  have p5_10 : m5.regs.get? .x10 = some (c.a.input) := by
    simp (disch := decide) only [m5,advance_known,advance_other,store_other,redirected,proceeded,m4,h.stack,h.eventPtr,h.statePtr]
  have ex5 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 5 m5) _ (.Regidx 10) (.Regidx 15) .ADDI (c.a.input) 24
    (reg10 _ _ ((prepare_read (by decide)).trans p5_10)) (put15 _ _)
  let m6 := advanceRegister c.base 5 m5 .x15 (c.a.source)
  obtain ⟨h5,l6⟩ := l5.writeReg (j:=6) e .x15 (c.a.source) rfl (by decide) rfl ex5
  have r5 : Recorded c (event c.base 5) m5 m6 := h5.recorded rfl
  have p6_11 : m6.regs.get? .x11 = some (c.a.state) := by
    simp (disch := decide) only [m6,advance_known,advance_other,store_other,redirected,proceeded,m5,m4,h.stack,h.eventPtr,h.statePtr]
  have ok6 : c.access (c.a.state+1352) 8 := (.inl ⟨rfl,(.inr (.inr (.inl rfl)))⟩)
  have value6 : loadWord p m6 (c.a.state+1352) = word c.a.q.count := by
    rw [readView]; exact h.fresh.count
  let m7 := advanceRegister c.base 6 m6 .x16 (word c.a.q.count)
  obtain ⟨h6,l7⟩ := l6.load (j:=7) (ptr:=c.a.state) (a:=c.a.state+1352) (word:=word c.a.q.count) e
    (.Regidx 11) (.Regidx 16) 1352 .x16 id rfl ok6 (e.readAligned _ _ ok6) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p6_11)) value6 put16 rfl (by decide) rfl
  have r6 : Recorded c (event c.base 6 (some (c.a.state+1352,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x11).map fun a => (a+1352#64,8)) = _
    rw [p6_11]; rfl
  have p7_11 : m7.regs.get? .x11 = some (c.a.state) := by
    simp (disch := decide) only [m7,advance_known,advance_other,store_other,redirected,proceeded,m6,m5,m4,h.stack,h.eventPtr,h.statePtr]
  have ok7 : c.access (c.a.state+1344) 8 := (.inl ⟨rfl,(.inr (.inr (.inr (.inl rfl))))⟩)
  have value7 : loadWord p m7 (c.a.state+1344) = word c.a.topicStart := by
    rw [readView]; exact h.fresh.table
  let m8 := advanceRegister c.base 7 m7 .x17 (word c.a.topicStart)
  obtain ⟨h7,l8⟩ := l7.load (j:=8) (ptr:=c.a.state) (a:=c.a.state+1344) (word:=word c.a.topicStart) e
    (.Regidx 11) (.Regidx 17) 1344 .x17 id rfl ok7 (e.readAligned _ _ ok7) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p7_11)) value7 put17 rfl (by decide) rfl
  have r7 : Recorded c (event c.base 7 (some (c.a.state+1344,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x11).map fun a => (a+1344#64,8)) = _
    rw [p7_11]; rfl
  have p8_11 : m8.regs.get? .x11 = some (c.a.state) := by
    simp (disch := decide) only [m8,advance_known,advance_other,store_other,redirected,proceeded,m7,m6,m5,m4,h.stack,h.eventPtr,h.statePtr]
  have p8_17 : m8.regs.get? .x17 = some (word c.a.topicStart) := by
    simp (disch := decide) only [m8,advance_known,advance_other,store_other,redirected,proceeded,m7,m6,m5,m4,h.stack,h.eventPtr,h.statePtr]
  have ex8 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 8 m8) _ (.Regidx 11) (.Regidx 17) (.Regidx 11) .ADD (c.a.state) (word c.a.topicStart)
    (reg11 _ _ ((prepare_read (by decide)).trans p8_11)) (reg17 _ _ ((prepare_read (by decide)).trans p8_17)) (put11 _ _)
  let m9 := advanceRegister c.base 8 m8 .x11 (c.a.topics)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x11 (c.a.topics) rfl (by decide) rfl ex8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  have ex9 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 9 m9) _ (.Regidx 0) (.Regidx 10) .ADDI (0#64) 0
    rfl (put10 _ _)
  have same9 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same9] at ex9
  let m10 := advanceRegister c.base 9 m9 .x10 (0#64)
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x10 (0#64) rfl (by decide) rfl ex9
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  refine ⟨m10,?_,⟨⟨⟨⟨l10.stable,h.frame,h.saved⟩,l10.pc,?_⟩,h.fresh,h.untouched⟩,?_,?_,?_,?_,?_⟩⟩
  · exact (r4 (r5 (r6 (r7 (r8 (r9 (.done _)))))))
  all_goals simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.eventPtr,h.statePtr,id,topicNext,indexStep]
  all_goals simp [Args.topic,word]

end Libp2p.OnUnsubscribe.RISCV64
