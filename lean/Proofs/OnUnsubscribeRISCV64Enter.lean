import Proofs.OnUnsubscribeRISCV64Tracking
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
theorem savedWord (e : Boundary c p s) (m : Arm64.Memory) (x y v : Word)
    (w : c.localWord x) (k : c.localWord y) (ne : x ≠ y) : (m.write64 x v).read64 y = m.read64 y :=
  (keepStore _ _ (e.isolated _ w _ k ne).flip).whole

theorem savedHere (m : Arm64.Memory) (x v : Word) : (m.write64 x v).read64 x = v :=
  RandomBlock.store_load _ _ _

theorem initialData (e : Boundary c p s) : Inputs c.a (view p s).read64 (view p s).read8 := by
  rw [← show loadWord p s = (view p s).read64 from funext (readView _ _)]
  exact e.inputs

theorem enter (e : Boundary c p s) :
    ∃ t, Segment c.base c.caller s (leadEvents c) t ∧ Starting c p s t := by
  have entry : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero,e.pc]
  have l : Live c p s s 0 := ⟨Stable.refl p s,e.image,entry⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack :=
    (prepare_read (by decide : Register.x2 ≠ .nextPC)).trans e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-128#12) input
  have adjust : c.stack + (-128#12).signExtend 64 = c.frame := by
    rw [Call.frame,BitVec.sub_eq_add_neg];rfl
  rw [adjust] at ex
  let m1 := advanceRegister c.base 0 s .x2 c.frame
  obtain ⟨h,l1⟩ := l.writeReg (j:=1) e .x2 c.frame rfl (by decide) rfl ex
  have r0 : Recorded c (event c.base 0) s m1 := h.recorded rfl
  have sp : m1.regs.get? .x2 = some c.frame := advance_known _ _ _ _ _ (by decide)
  have link : m1.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m1,advance_other,e.returnPtr]
  have u1 : Untouched c.a (view p s) (view p m1) := fun _ _ => rfl
  have f1 : Same c p s m1 := fun _ _ _ => rfl
  have arg10 : m1.regs.get? .x10 = some c.a.input := by
    simp (disch := decide) only [m1,advance_other,e.input]
  have arg11 : m1.regs.get? .x11 = some c.a.state := by
    simp (disch := decide) only [m1,advance_other,e.state]
  have arg12 : m1.regs.get? .x12 = some c.a.now := by
    simp (disch := decide) only [m1,advance_other,e.now]
  have p1_2 : m1.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m1,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12]
  have p1_1 : m1.regs.get? .x1 = some (c.caller) := by
    simp (disch := decide) only [m1,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12]
  have ok1 : c.writable (c.frame+8) := (.inl (.inl rfl))
  let m2 := storeAdvanced p c.base 1 m1 (c.frame+8) (c.caller)
  obtain ⟨h1,l2⟩ := l1.store (j:=2) (ptr:=c.frame) (a:=c.frame+8) (word:=c.caller) e
    (.Regidx 1) (.Regidx 2) 8 rfl ok1 (e.writeAligned _ ok1) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p1_2)) (read_x1 _ _ ((prepare_read (by decide)).trans p1_1)) rfl
  have r1 : Recorded c (event c.base 1 (some (c.frame+8,8))) m1 m2 := by
    apply h1.recorded
    change event c.base 1 ((m1.regs.get? .x2).map fun a => (a+8#64,8)) = _
    rw [p1_2]; rfl
  have p2_2 : m2.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m2,m1,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12]
  have p2_11 : m2.regs.get? .x11 = some (c.a.state) := by
    simp (disch := decide) only [m2,m1,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12]
  have ok2 : c.writable (c.frame+16) := (.inl (.inr (.inl rfl)))
  let m3 := storeAdvanced p c.base 2 m2 (c.frame+16) (c.a.state)
  obtain ⟨h2,l3⟩ := l2.store (j:=3) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 11) (.Regidx 2) 16 rfl ok2 (e.writeAligned _ ok2) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p2_2)) (reg11 _ _ ((prepare_read (by decide)).trans p2_11)) rfl
  have r2 : Recorded c (event c.base 2 (some (c.frame+16,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p2_2]; rfl
  have p3_2 : m3.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m3,m2,m1,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12]
  have p3_12 : m3.regs.get? .x12 = some (c.a.now) := by
    simp (disch := decide) only [m3,m2,m1,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12]
  have ok3 : c.writable (c.frame+112) := (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))))
  let m4 := storeAdvanced p c.base 3 m3 (c.frame+112) (c.a.now)
  obtain ⟨h3,l4⟩ := l3.store (j:=4) (ptr:=c.frame) (a:=c.frame+112) (word:=c.a.now) e
    (.Regidx 12) (.Regidx 2) 112 rfl ok3 (e.writeAligned _ ok3) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p3_2)) (reg12 _ _ ((prepare_read (by decide)).trans p3_12)) rfl
  have r3 : Recorded c (event c.base 3 (some (c.frame+112,8))) m3 m4 := by
    apply h3.recorded
    change event c.base 3 ((m3.regs.get? .x2).map fun a => (a+112#64,8)) = _
    rw [p3_2]; rfl
  have f2 : Same c p s m2 := store_frame e f1 ok1
  have u2 : Untouched c.a (view p s) (view p m2) := by
    rw [show view p m2 = _ from store_view e c.base 1 m1 (c.frame+8) (c.caller)]
    exact u1.trans (localUntouched e _ (.inl rfl) _)
  have f3 : Same c p s m3 := store_frame e f2 ok2
  have u3 : Untouched c.a (view p s) (view p m3) := by
    rw [show view p m3 = _ from store_view e c.base 2 m2 (c.frame+16) (c.a.state)]
    exact u2.trans (localUntouched e _ (.inr (.inl rfl)) _)
  have f4 : Same c p s m4 := store_frame e f3 ok3
  have u4 : Untouched c.a (view p s) (view p m4) := by
    rw [show view p m4 = _ from store_view e c.base 3 m3 (c.frame+112) (c.a.now)]
    exact u3.trans (localUntouched e _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) _)
  have hs : Slots c s (view p m4) := by
    simp only [m4,m3,m2,store_view e]
    refine ⟨?_ ,?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+112) (c.frame+8) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (.inl rfl) (by simp [BitVec.add_assoc]),
          savedWord e _ (c.frame+16) (c.frame+8) _ (.inr (.inl rfl)) (.inl rfl) (by simp [BitVec.add_assoc]),
          savedHere]
    · rw [savedWord e _ (c.frame+112) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc]),
          savedHere]
    · rw [savedHere]
  refine ⟨m4,(r0 (r1 (r2 (r3 (.done _))))),⟨⟨⟨l4.stable,f4,hs⟩,l4.pc,?_⟩,(initialData e).keep e.geometry u4,u4⟩,?_,?_⟩
  all_goals simp (disch := decide) only [m4,m3,m2,store_other,sp,arg10,arg11]

end Libp2p.OnUnsubscribe.RISCV64
