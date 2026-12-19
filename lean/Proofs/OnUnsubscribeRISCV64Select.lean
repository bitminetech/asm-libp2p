import Proofs.OnUnsubscribeRISCV64Search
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

structure Selected (c : Call) (p : Mapping) (s t : Machine) (i : Nat) : Prop extends
    Looking c p s t (c.base+128) where
  cell : t.regs.get? .x10 = some (word i)
  topic : t.regs.get? .x11 = some (c.a.topic i)
  flags : t.regs.get? .x17 = some ((c.a.q.topic i).flags)

theorem choose (e : Boundary c p s) (h : LocatedRow c p s t (some i))
    (found : OnUnsubscribe.target c.a.q = some i) (test : subscribed (c.a.q.topic i)) :
    ∃ u, Segment c.base c.caller t (selectEvents c i) u ∧ Selected c p s u i := by
  have hi := targetBound found
  obtain ⟨cell,topic⟩ := h.placed i rfl
  have pc : t.regs.get? .PC = some (c.base+116) := h.ipAt
  have bit : (c.a.q.topic i).flags &&& 1#64 ≠ 0#64 := test
  let m29 := t
  have l29 : Live c p s m29 29 := ⟨h.stable,loaded e h.frame,pc⟩
  have p29_11 : m29.regs.get? .x11 = some (c.a.topic i) := by
    simp (disch := decide) only [m29,advance_known,advance_other,store_other,redirected,proceeded,h.stack,cell,topic]
  have ok29 : c.access (c.a.topic i+8) 8 := (.inl ⟨rfl,(.inr (.inr (.inr (.inr (.inl ⟨i,hi,(.inr (.inr (.inl rfl)))⟩)))))⟩)
  have value29 : loadWord p m29 (c.a.topic i+8) = (c.a.q.topic i).flags := by
    rw [readView];exact h.fresh.flags i hi
  let m30 := advanceRegister c.base 29 m29 .x17 ((c.a.q.topic i).flags)
  obtain ⟨h29,l30⟩ := l29.load (j:=30) (ptr:=c.a.topic i) (a:=c.a.topic i+8) (word:=(c.a.q.topic i).flags) e
    (.Regidx 11) (.Regidx 17) 8 .x17 id rfl ok29 (e.readAligned _ _ ok29) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p29_11)) value29 put17 rfl (by decide) rfl
  have r29 : Recorded c (event c.base 29 (some (c.a.topic i+8,8))) m29 m30 := by
    apply h29.recorded
    change event c.base 29 ((m29.regs.get? .x11).map fun a => (a+8#64,8)) = _
    rw [p29_11]; rfl
  have p30_17 : m30.regs.get? .x17 = some ((c.a.q.topic i).flags) := by
    simp (disch := decide) only [m30,advance_known,advance_other,store_other,redirected,proceeded,m29,h.stack,cell,topic]
  have ex30 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 30 m30) _ (.Regidx 17) (.Regidx 5) .ANDI ((c.a.q.topic i).flags) 1
    (reg17 _ _ ((prepare_read (by decide)).trans p30_17)) (put5 _ _)
  let m31 := advanceRegister c.base 30 m30 .x5 ((c.a.q.topic i).flags &&& 1#64)
  obtain ⟨h30,l31⟩ := l30.writeReg (j:=31) e .x5 ((c.a.q.topic i).flags &&& 1#64) rfl (by decide) rfl ex30
  have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
  have p31_5 : m31.regs.get? .x5 = some ((c.a.q.topic i).flags &&& 1#64) := by
    simp (disch := decide) only [m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,h.stack,cell,topic,show (7:Word) = 7#64 from rfl]
  have run31 := (stepBranch (j:=107) (k:=32) e l31 304
    (.Regidx 5) (.Regidx 0) .BEQ ((c.a.q.topic i).flags &&& 1#64) (0#64) rfl rfl rfl (reg5 _ _ ((prepare_read (by decide)).trans p31_5)) rfl).1
  have test31 : BehaviourPenalty.RISCV64.branchTaken .BEQ ((c.a.q.topic i).flags &&& 1#64) (0#64) = false := by
    exact beq_eq_false_iff_ne.mpr bit
  rw [test31] at run31
  let m32 := proceed c.base 31 m31
  obtain ⟨h31,l32⟩ := l31.fall (j:=32) e rfl run31
  have r31 : Recorded c (event c.base 31) m31 m32 := h31.recorded rfl
  refine ⟨m32,?_,⟨⟨⟨⟨l32.stable,h.frame,h.saved⟩,l32.pc,?_⟩,h.fresh,h.untouched⟩,?_,?_,?_⟩⟩
  · exact (r29 (r30 (r31 (.done _))))
  all_goals simp (disch := decide) only [m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,h.stack,cell,topic,id]

theorem inactive (e : Boundary c p s) (h : LocatedRow c p s t (some i))
    (found : OnUnsubscribe.target c.a.q = some i) (test : ¬subscribed (c.a.q.topic i)) :
    ∃ u, Segment c.base c.caller t (selectEvents c i) u ∧ Looking c p s u (c.base+428) := by
  have hi := targetBound found
  obtain ⟨cell,topic⟩ := h.placed i rfl
  have pc : t.regs.get? .PC = some (c.base+116) := h.ipAt
  have bit : (c.a.q.topic i).flags &&& 1#64 = 0#64 := by simpa [subscribed] using test
  let m29 := t
  have l29 : Live c p s m29 29 := ⟨h.stable,loaded e h.frame,pc⟩
  have p29_11 : m29.regs.get? .x11 = some (c.a.topic i) := by
    simp (disch := decide) only [m29,advance_known,advance_other,store_other,redirected,proceeded,h.stack,cell,topic]
  have ok29 : c.access (c.a.topic i+8) 8 := (.inl ⟨rfl,(.inr (.inr (.inr (.inr (.inl ⟨i,hi,(.inr (.inr (.inl rfl)))⟩)))))⟩)
  have value29 : loadWord p m29 (c.a.topic i+8) = (c.a.q.topic i).flags := by
    rw [readView];exact h.fresh.flags i hi
  let m30 := advanceRegister c.base 29 m29 .x17 ((c.a.q.topic i).flags)
  obtain ⟨h29,l30⟩ := l29.load (j:=30) (ptr:=c.a.topic i) (a:=c.a.topic i+8) (word:=(c.a.q.topic i).flags) e
    (.Regidx 11) (.Regidx 17) 8 .x17 id rfl ok29 (e.readAligned _ _ ok29) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p29_11)) value29 put17 rfl (by decide) rfl
  have r29 : Recorded c (event c.base 29 (some (c.a.topic i+8,8))) m29 m30 := by
    apply h29.recorded
    change event c.base 29 ((m29.regs.get? .x11).map fun a => (a+8#64,8)) = _
    rw [p29_11]; rfl
  have p30_17 : m30.regs.get? .x17 = some ((c.a.q.topic i).flags) := by
    simp (disch := decide) only [m30,advance_known,advance_other,store_other,redirected,proceeded,m29,h.stack,cell,topic]
  have ex30 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 30 m30) _ (.Regidx 17) (.Regidx 5) .ANDI ((c.a.q.topic i).flags) 1
    (reg17 _ _ ((prepare_read (by decide)).trans p30_17)) (put5 _ _)
  let m31 := advanceRegister c.base 30 m30 .x5 ((c.a.q.topic i).flags &&& 1#64)
  obtain ⟨h30,l31⟩ := l30.writeReg (j:=31) e .x5 ((c.a.q.topic i).flags &&& 1#64) rfl (by decide) rfl ex30
  have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
  have p31_5 : m31.regs.get? .x5 = some ((c.a.q.topic i).flags &&& 1#64) := by
    simp (disch := decide) only [m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,h.stack,cell,topic,show (7:Word) = 7#64 from rfl]
  have run31 := (stepBranch (j:=107) (k:=32) e l31 304
    (.Regidx 5) (.Regidx 0) .BEQ ((c.a.q.topic i).flags &&& 1#64) (0#64) rfl rfl rfl (reg5 _ _ ((prepare_read (by decide)).trans p31_5)) rfl).1
  have test31 : BehaviourPenalty.RISCV64.branchTaken .BEQ ((c.a.q.topic i).flags &&& 1#64) (0#64) = true := by
    exact beq_iff_eq.mpr bit
  rw [test31] at run31
  let m107 := redirect c.base 31 107 m31
  obtain ⟨h31,l107⟩ := l31.taken (j:=107) e run31
  have r31 : Recorded c (event c.base 31) m31 m107 := h31.recorded rfl
  refine ⟨m107,?_,⟨⟨⟨l107.stable,h.frame,h.saved⟩,l107.pc,?_⟩,h.fresh,h.untouched⟩⟩
  · exact (r29 (r30 (r31 (.done _))))
  all_goals simp (disch := decide) only [m107,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,h.stack,cell,topic,id]


end Libp2p.OnUnsubscribe.RISCV64
