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

theorem takeInspect (e : Boundary c p s) (h : Tracking c p s t i (c.base+40))
    (hi : i < c.a.q.count)
    (used : (c.a.q.topic i).used ≠ 0#64)
    (sz : (c.a.q.topic i).name.length = c.a.q.name.length) :
    ∃ u, Segment c.base c.caller t (doneEvents c ++ usedEvents c i ++ sizeEvents c i ++ matchStartEvents c) u ∧ Comparing c p s u i 0 := by
  have more := countDown e.geometry hi
  have sameSize := congrArg word sz
  let m10 := t
  have l10 : Live c p s m10 10 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p10_16 : m10.regs.get? .x16 = some (word (c.a.q.count - i)) := by
    simp (disch := decide) only [m10,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,show (7:Word) = 7#64 from rfl]
  have run10 := (stepBranch (j:=107) (k:=11) e l10 388
    (.Regidx 16) (.Regidx 0) .BEQ (word (c.a.q.count - i)) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p10_16)) rfl).1
  have test10 : BehaviourPenalty.RISCV64.branchTaken .BEQ (word (c.a.q.count - i)) (0#64) = false := by
    exact beq_eq_false_iff_ne.mpr more
  rw [test10] at run10
  let m11 := proceed c.base 10 m10
  obtain ⟨h10,l11⟩ := l10.fall (j:=11) e rfl run10
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
  have p11_11 : m11.regs.get? .x11 = some (c.a.topic i) := by
    simp (disch := decide) only [m11,advance_known,advance_other,store_other,redirected,proceeded,m10,h.stack,h.cell,h.topic,h.size,h.src,h.count]
  have ok11 : c.access (c.a.topic i) 8 := (.inl ⟨rfl,(.inr (.inr (.inr (.inr (.inl ⟨i,hi,(.inl rfl)⟩)))))⟩)
  have value11 : loadWord p m11 (c.a.topic i) = (c.a.q.topic i).used := by
    rw [readView]; exact h.fresh.used i hi
  let m12 := advanceRegister c.base 11 m11 .x17 ((c.a.q.topic i).used)
  obtain ⟨h11,l12⟩ := l11.load (j:=12) (ptr:=c.a.topic i) (a:=c.a.topic i) (word:=(c.a.q.topic i).used) e
    (.Regidx 11) (.Regidx 17) 0 .x17 id rfl ok11 (e.readAligned _ _ ok11) (by change c.a.topic i + 0#64 = _; simp)
    (reg11 _ _ ((prepare_read (by decide)).trans p11_11)) value11 put17 rfl (by decide) rfl
  have r11 : Recorded c (event c.base 11 (some (c.a.topic i,8))) m11 m12 := by
    apply h11.recorded
    change event c.base 11 ((m11.regs.get? .x11).map fun a => (a+0#64,8)) = _
    rw [p11_11]; simp
  have p12_17 : m12.regs.get? .x17 = some ((c.a.q.topic i).used) := by
    simp (disch := decide) only [m12,m11,m10,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,show (7:Word) = 7#64 from rfl]
  have run12 := (stepBranch (j:=25) (k:=13) e l12 52
    (.Regidx 17) (.Regidx 0) .BEQ ((c.a.q.topic i).used) (0#64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p12_17)) rfl).1
  have test12 : BehaviourPenalty.RISCV64.branchTaken .BEQ ((c.a.q.topic i).used) (0#64) = false := by
    exact beq_eq_false_iff_ne.mpr used
  rw [test12] at run12
  let m13 := proceed c.base 12 m12
  obtain ⟨h12,l13⟩ := l12.fall (j:=13) e rfl run12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  have p13_11 : m13.regs.get? .x11 = some (c.a.topic i) := by
    simp (disch := decide) only [m13,advance_known,advance_other,store_other,redirected,proceeded,m12,m11,m10,h.stack,h.cell,h.topic,h.size,h.src,h.count]
  have ok13 : c.access (c.a.topic i+16) 8 := (.inl ⟨rfl,(.inr (.inr (.inr (.inr (.inl ⟨i,hi,(.inr (.inl rfl))⟩)))))⟩)
  have value13 : loadWord p m13 (c.a.topic i+16) = word (c.a.q.topic i).name.length := by
    rw [readView]; exact h.fresh.sizes i hi used
  let m14 := advanceRegister c.base 13 m13 .x17 (word (c.a.q.topic i).name.length)
  obtain ⟨h13,l14⟩ := l13.load (j:=14) (ptr:=c.a.topic i) (a:=c.a.topic i+16) (word:=word (c.a.q.topic i).name.length) e
    (.Regidx 11) (.Regidx 17) 16 .x17 id rfl ok13 (e.readAligned _ _ ok13) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p13_11)) value13 put17 rfl (by decide) rfl
  have r13 : Recorded c (event c.base 13 (some (c.a.topic i+16,8))) m13 m14 := by
    apply h13.recorded
    change event c.base 13 ((m13.regs.get? .x11).map fun a => (a+16#64,8)) = _
    rw [p13_11]; rfl
  have p14_17 : m14.regs.get? .x17 = some (word (c.a.q.topic i).name.length) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,show (7:Word) = 7#64 from rfl]
  have p14_14 : m14.regs.get? .x14 = some (word c.a.q.name.length) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,show (7:Word) = 7#64 from rfl]
  have run14 := (stepBranch (j:=25) (k:=15) e l14 44
    (.Regidx 17) (.Regidx 14) .BNE (word (c.a.q.topic i).name.length) (word c.a.q.name.length) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p14_17)) (reg14 _ _ ((prepare_read (by decide)).trans p14_14))).1
  have test14 : BehaviourPenalty.RISCV64.branchTaken .BNE (word (c.a.q.topic i).name.length) (word c.a.q.name.length) = false := by
    exact bne_eq_false_iff_eq.mpr sameSize
  rw [test14] at run14
  let m15 := proceed c.base 14 m14
  obtain ⟨h14,l15⟩ := l14.fall (j:=15) e rfl run14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  have p15_11 : m15.regs.get? .x11 = some (c.a.topic i) := by
    simp (disch := decide) only [m15,advance_known,advance_other,store_other,redirected,proceeded,m14,m13,m12,m11,m10,h.stack,h.cell,h.topic,h.size,h.src,h.count]
  have ex15 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 15 m15) _ (.Regidx 11) (.Regidx 12) .ADDI (c.a.topic i) 32
    (reg11 _ _ ((prepare_read (by decide)).trans p15_11)) (put12 _ _)
  let m16 := advanceRegister c.base 15 m15 .x12 (c.a.topic i+32)
  obtain ⟨h15,l16⟩ := l15.writeReg (j:=16) e .x12 (c.a.topic i+32) rfl (by decide) rfl ex15
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  have ex16 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 16 m16) _ (.Regidx 0) (.Regidx 13) .ADDI (0#64) 0
    rfl (put13 _ _)
  have same16 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same16] at ex16
  let m17 := advanceRegister c.base 16 m16 .x13 (0#64)
  obtain ⟨h16,l17⟩ := l16.writeReg (j:=17) e .x13 (0#64) rfl (by decide) rfl ex16
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  refine ⟨m17,?_,⟨⟨⟨⟨⟨l17.stable,h.frame,h.saved⟩,l17.pc,?_⟩,h.fresh,h.untouched⟩,?_,?_,?_,?_,?_⟩,?_,?_⟩⟩
  · exact (r10 (r11 (r12 (r13 (r14 (r15 (r16 (.done _))))))))
  all_goals simp (disch := decide) only [m17,m16,m15,m14,m13,m12,m11,m10,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,id,topicNext,indexStep]
  all_goals simp [Args.topic,word]

end Libp2p.OnUnsubscribe.RISCV64
