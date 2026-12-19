import Proofs.OnUnsubscribeRISCV64Sending
noncomputable section

namespace Libp2p.OnUnsubscribe.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open MplexHeader.RISCV64 (execute_stack_adjust)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
variable {i j : Nat}

theorem releaseTopic (e : Boundary c p s)
    (h : AnnounceDone c p s t i) (yes : active c.a.q i) (test : release c.a i (view p t)) :
    ∃ u, Segment c.base c.caller t (tidyEvents c i ++ clearEvents c i) u ∧ At c p s u (c.base+428) ∧
      tidy c.a i (published c p s i) (project c.a (view p u)) := by
  have hi := targetBound yes.1
  have bits : (view p t).read64 (c.a.topic i+8) ||| (view p t).read64 (c.a.topic i+312) ||| (view p t).read64 (c.a.topic i+288) ||| (view p t).read64 (c.a.topic i+296) = 0#64 :=
    (TopicTidy.gate _ _ _ _).mpr test
  have data : ∃ j, active c.a.q j ∧ (c.a.topic i = c.a.topic j+8 ∨ c.a.topic i = c.a.topic j) :=
    ⟨i,yes,.inr rfl⟩
  let a := (view p t).write64 (c.a.topic i) 0
  have saved : Slots c s a := savedData e h.saved (fun _ => Args.edit e.geometry data)
  have prior : tidy c.a i (published c p s i) (project c.a a) := by
    refine ⟨_,h.prior,?_⟩
    rw [if_pos test]
  let m97 := t
  have l97 : Live c p s m97 97 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p97_2 : m97.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m97,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok97 : c.access (c.frame+24) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inl rfl))))⟩)
  have value97 : loadWord p m97 (c.frame+24) = c.a.topic i := by
    rw [readView];exact h.rack.place
  let m98 := advanceRegister c.base 97 m97 .x10 (c.a.topic i)
  obtain ⟨h97,l98⟩ := l97.load (j:=98) (ptr:=c.frame) (a:=c.frame+24) (word:=c.a.topic i) e
    (.Regidx 2) (.Regidx 10) 24 .x10 id rfl ok97 (e.readAligned _ _ ok97) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p97_2)) value97 put10 rfl (by decide) rfl
  have r97 : Recorded c (event c.base 97 (some (c.frame+24,8))) m97 m98 := by
    apply h97.recorded
    change event c.base 97 ((m97.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p97_2]; rfl
  have p98_10 : m98.regs.get? .x10 = some (c.a.topic i) := by
    simp (disch := decide) only [m98,advance_known,advance_other,store_other,redirected,proceeded,m97,h.stack]
  have ok98 : c.access (c.a.topic i+8) 8 := (.inl ⟨rfl,(.inr (.inr (.inr (.inr (.inl ⟨i,hi,(.inr (.inr (.inl rfl)))⟩)))))⟩)
  have value98 : loadWord p m98 (c.a.topic i+8) = (view p t).read64 (c.a.topic i+8) := by
    rw [readView];try rfl
  let m99 := advanceRegister c.base 98 m98 .x11 ((view p t).read64 (c.a.topic i+8))
  obtain ⟨h98,l99⟩ := l98.load (j:=99) (ptr:=c.a.topic i) (a:=c.a.topic i+8) (word:=(view p t).read64 (c.a.topic i+8)) e
    (.Regidx 10) (.Regidx 11) 8 .x11 id rfl ok98 (e.readAligned _ _ ok98) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p98_10)) value98 put11 rfl (by decide) rfl
  have r98 : Recorded c (event c.base 98 (some (c.a.topic i+8,8))) m98 m99 := by
    apply h98.recorded
    change event c.base 98 ((m98.regs.get? .x10).map fun a => (a+8#64,8)) = _
    rw [p98_10]; rfl
  have p99_10 : m99.regs.get? .x10 = some (c.a.topic i) := by
    simp (disch := decide) only [m99,advance_known,advance_other,store_other,redirected,proceeded,m98,m97,h.stack]
  have ok99 : c.access (c.a.topic i+312) 8 := (.inl ⟨rfl,(.inr (.inr (.inr (.inr (.inl ⟨i,hi,(.inr (.inr (.inr (.inl rfl))))⟩)))))⟩)
  have value99 : loadWord p m99 (c.a.topic i+312) = (view p t).read64 (c.a.topic i+312) := by
    rw [readView];try rfl
  let m100 := advanceRegister c.base 99 m99 .x12 ((view p t).read64 (c.a.topic i+312))
  obtain ⟨h99,l100⟩ := l99.load (j:=100) (ptr:=c.a.topic i) (a:=c.a.topic i+312) (word:=(view p t).read64 (c.a.topic i+312)) e
    (.Regidx 10) (.Regidx 12) 312 .x12 id rfl ok99 (e.readAligned _ _ ok99) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p99_10)) value99 put12 rfl (by decide) rfl
  have r99 : Recorded c (event c.base 99 (some (c.a.topic i+312,8))) m99 m100 := by
    apply h99.recorded
    change event c.base 99 ((m99.regs.get? .x10).map fun a => (a+312#64,8)) = _
    rw [p99_10]; rfl
  have p100_11 : m100.regs.get? .x11 = some ((view p t).read64 (c.a.topic i+8)) := by
    simp (disch := decide) only [m100,advance_known,advance_other,store_other,redirected,proceeded,m99,m98,m97,h.stack]
  have p100_12 : m100.regs.get? .x12 = some ((view p t).read64 (c.a.topic i+312)) := by
    simp (disch := decide) only [m100,advance_known,advance_other,store_other,redirected,proceeded,m99,m98,m97,h.stack]
  have ex100 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 100 m100) _ (.Regidx 11) (.Regidx 12) (.Regidx 11) .OR ((view p t).read64 (c.a.topic i+8)) ((view p t).read64 (c.a.topic i+312))
    (reg11 _ _ ((prepare_read (by decide)).trans p100_11)) (reg12 _ _ ((prepare_read (by decide)).trans p100_12)) (put11 _ _)
  let m101 := advanceRegister c.base 100 m100 .x11 ((view p t).read64 (c.a.topic i+8) ||| (view p t).read64 (c.a.topic i+312))
  obtain ⟨h100,l101⟩ := l100.writeReg (j:=101) e .x11 ((view p t).read64 (c.a.topic i+8) ||| (view p t).read64 (c.a.topic i+312)) rfl (by decide) rfl ex100
  have r100 : Recorded c (event c.base 100) m100 m101 := h100.recorded rfl
  have p101_10 : m101.regs.get? .x10 = some (c.a.topic i) := by
    simp (disch := decide) only [m101,advance_known,advance_other,store_other,redirected,proceeded,m100,m99,m98,m97,h.stack]
  have ok101 : c.access (c.a.topic i+288) 8 := (.inl ⟨rfl,(.inr (.inr (.inr (.inr (.inl ⟨i,hi,(.inr (.inr (.inr (.inr (.inl rfl)))))⟩)))))⟩)
  have value101 : loadWord p m101 (c.a.topic i+288) = (view p t).read64 (c.a.topic i+288) := by
    rw [readView];try rfl
  let m102 := advanceRegister c.base 101 m101 .x12 ((view p t).read64 (c.a.topic i+288))
  obtain ⟨h101,l102⟩ := l101.load (j:=102) (ptr:=c.a.topic i) (a:=c.a.topic i+288) (word:=(view p t).read64 (c.a.topic i+288)) e
    (.Regidx 10) (.Regidx 12) 288 .x12 id rfl ok101 (e.readAligned _ _ ok101) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p101_10)) value101 put12 rfl (by decide) rfl
  have r101 : Recorded c (event c.base 101 (some (c.a.topic i+288,8))) m101 m102 := by
    apply h101.recorded
    change event c.base 101 ((m101.regs.get? .x10).map fun a => (a+288#64,8)) = _
    rw [p101_10]; rfl
  have p102_11 : m102.regs.get? .x11 = some ((view p t).read64 (c.a.topic i+8) ||| (view p t).read64 (c.a.topic i+312)) := by
    simp (disch := decide) only [m102,advance_known,advance_other,store_other,redirected,proceeded,m101,m100,m99,m98,m97,h.stack]
  have p102_12 : m102.regs.get? .x12 = some ((view p t).read64 (c.a.topic i+288)) := by
    simp (disch := decide) only [m102,advance_known,advance_other,store_other,redirected,proceeded,m101,m100,m99,m98,m97,h.stack]
  have ex102 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 102 m102) _ (.Regidx 11) (.Regidx 12) (.Regidx 11) .OR ((view p t).read64 (c.a.topic i+8) ||| (view p t).read64 (c.a.topic i+312)) ((view p t).read64 (c.a.topic i+288))
    (reg11 _ _ ((prepare_read (by decide)).trans p102_11)) (reg12 _ _ ((prepare_read (by decide)).trans p102_12)) (put11 _ _)
  let m103 := advanceRegister c.base 102 m102 .x11 ((view p t).read64 (c.a.topic i+8) ||| (view p t).read64 (c.a.topic i+312) ||| (view p t).read64 (c.a.topic i+288))
  obtain ⟨h102,l103⟩ := l102.writeReg (j:=103) e .x11 ((view p t).read64 (c.a.topic i+8) ||| (view p t).read64 (c.a.topic i+312) ||| (view p t).read64 (c.a.topic i+288)) rfl (by decide) rfl ex102
  have r102 : Recorded c (event c.base 102) m102 m103 := h102.recorded rfl
  have p103_10 : m103.regs.get? .x10 = some (c.a.topic i) := by
    simp (disch := decide) only [m103,advance_known,advance_other,store_other,redirected,proceeded,m102,m101,m100,m99,m98,m97,h.stack]
  have ok103 : c.access (c.a.topic i+296) 8 := (.inl ⟨rfl,(.inr (.inr (.inr (.inr (.inl ⟨i,hi,(.inr (.inr (.inr (.inr (.inr rfl)))))⟩)))))⟩)
  have value103 : loadWord p m103 (c.a.topic i+296) = (view p t).read64 (c.a.topic i+296) := by
    rw [readView];try rfl
  let m104 := advanceRegister c.base 103 m103 .x12 ((view p t).read64 (c.a.topic i+296))
  obtain ⟨h103,l104⟩ := l103.load (j:=104) (ptr:=c.a.topic i) (a:=c.a.topic i+296) (word:=(view p t).read64 (c.a.topic i+296)) e
    (.Regidx 10) (.Regidx 12) 296 .x12 id rfl ok103 (e.readAligned _ _ ok103) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p103_10)) value103 put12 rfl (by decide) rfl
  have r103 : Recorded c (event c.base 103 (some (c.a.topic i+296,8))) m103 m104 := by
    apply h103.recorded
    change event c.base 103 ((m103.regs.get? .x10).map fun a => (a+296#64,8)) = _
    rw [p103_10]; rfl
  have p104_11 : m104.regs.get? .x11 = some ((view p t).read64 (c.a.topic i+8) ||| (view p t).read64 (c.a.topic i+312) ||| (view p t).read64 (c.a.topic i+288)) := by
    simp (disch := decide) only [m104,advance_known,advance_other,store_other,redirected,proceeded,m103,m102,m101,m100,m99,m98,m97,h.stack]
  have p104_12 : m104.regs.get? .x12 = some ((view p t).read64 (c.a.topic i+296)) := by
    simp (disch := decide) only [m104,advance_known,advance_other,store_other,redirected,proceeded,m103,m102,m101,m100,m99,m98,m97,h.stack]
  have ex104 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 104 m104) _ (.Regidx 11) (.Regidx 12) (.Regidx 11) .OR ((view p t).read64 (c.a.topic i+8) ||| (view p t).read64 (c.a.topic i+312) ||| (view p t).read64 (c.a.topic i+288)) ((view p t).read64 (c.a.topic i+296))
    (reg11 _ _ ((prepare_read (by decide)).trans p104_11)) (reg12 _ _ ((prepare_read (by decide)).trans p104_12)) (put11 _ _)
  let m105 := advanceRegister c.base 104 m104 .x11 ((view p t).read64 (c.a.topic i+8) ||| (view p t).read64 (c.a.topic i+312) ||| (view p t).read64 (c.a.topic i+288) ||| (view p t).read64 (c.a.topic i+296))
  obtain ⟨h104,l105⟩ := l104.writeReg (j:=105) e .x11 ((view p t).read64 (c.a.topic i+8) ||| (view p t).read64 (c.a.topic i+312) ||| (view p t).read64 (c.a.topic i+288) ||| (view p t).read64 (c.a.topic i+296)) rfl (by decide) rfl ex104
  have r104 : Recorded c (event c.base 104) m104 m105 := h104.recorded rfl
  have p105_11 : m105.regs.get? .x11 = some ((view p t).read64 (c.a.topic i+8) ||| (view p t).read64 (c.a.topic i+312) ||| (view p t).read64 (c.a.topic i+288) ||| (view p t).read64 (c.a.topic i+296)) := by
    simp (disch := decide) only [m105,m104,m103,m102,m101,m100,m99,m98,m97,advance_known,advance_other,store_other,redirected,proceeded,h.stack,show (7:Word) = 7#64 from rfl]
  have run105 := (stepBranch (j:=107) (k:=106) e l105 8
    (.Regidx 11) (.Regidx 0) .BNE ((view p t).read64 (c.a.topic i+8) ||| (view p t).read64 (c.a.topic i+312) ||| (view p t).read64 (c.a.topic i+288) ||| (view p t).read64 (c.a.topic i+296)) (0#64) rfl rfl rfl (reg11 _ _ ((prepare_read (by decide)).trans p105_11)) rfl).1
  have test105 : BehaviourPenalty.RISCV64.branchTaken .BNE ((view p t).read64 (c.a.topic i+8) ||| (view p t).read64 (c.a.topic i+312) ||| (view p t).read64 (c.a.topic i+288) ||| (view p t).read64 (c.a.topic i+296)) (0#64) = false := by
    simp only [BehaviourPenalty.RISCV64.branchTaken,bne, beq_iff_eq.mpr bits];try rfl
  rw [test105] at run105
  let m106 := proceed c.base 105 m105
  obtain ⟨h105,l106⟩ := l105.fall (j:=106) e rfl run105
  have r105 : Recorded c (event c.base 105) m105 m106 := h105.recorded rfl
  have p106_10 : m106.regs.get? .x10 = some (c.a.topic i) := by
    simp (disch := decide) only [m106,advance_known,advance_other,store_other,redirected,proceeded,m105,m104,m103,m102,m101,m100,m99,m98,m97,h.stack]
  have ok106 : c.writable (c.a.topic i) := (.inr data)
  let m107 := storeAdvanced p c.base 106 m106 (c.a.topic i) (0#64)
  obtain ⟨h106,l107⟩ := l106.store (j:=107) (ptr:=c.a.topic i) (a:=c.a.topic i) (word:=0#64) e
    (.Regidx 0) (.Regidx 10) 0 rfl ok106 (e.writeAligned _ ok106) (by change c.a.topic i + 0#64 = _; simp)
    (reg10 _ _ ((prepare_read (by decide)).trans p106_10)) rfl rfl
  have r106 : Recorded c (event c.base 106 (some (c.a.topic i,8))) m106 m107 := by
    apply h106.recorded
    change event c.base 106 ((m106.regs.get? .x10).map fun a => (a+0#64,8)) = _
    rw [p106_10]; simp
  have fr : Same c p s m107 := store_frame (t:=m106) (b:=c.base) (i:=106) e h.frame ok106
  have eq : view p m107 = a := store_view e _ _ _ _ _
  refine ⟨m107,?_,⟨⟨l107.stable,fr,by rw [eq];exact saved⟩,l107.pc,?_⟩,
    by rw [eq];exact prior⟩
  · exact (r97 (r98 (r99 (r100 (r101 (r102 (r103 (r104 (r105 (r106 (.done _)))))))))))
  all_goals simp (disch := decide) only [m107,m106,m105,m104,m103,m102,m101,m100,m99,m98,m97,advance_known,advance_other,store_other,redirected,proceeded,h.stack,id]

end Libp2p.OnUnsubscribe.RISCV64
