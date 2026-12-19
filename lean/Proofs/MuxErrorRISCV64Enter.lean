import Models.MuxErrorRISCV64Events
import Proofs.MuxErrorRISCV64Begin
noncomputable section

namespace Libp2p.MuxError.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

open MplexHeader.RISCV64 (execute_stack_adjust)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
theorem savedWord (e : Boundary c p s) (m : Arm64.Memory) (x y v : Word)
    (w : c.localWord x) (k : c.localWord y) (ne : x ≠ y) : (m.write64 x v).read64 y = m.read64 y :=
  (keepStore _ _ (e.isolated _ w _ k ne).flip).whole

theorem savedHere (m : Arm64.Memory) (x v : Word) : (m.write64 x v).read64 x = v :=
  RandomBlock.store_load _ _ _

theorem initialData (e : Boundary c p s) : Inputs c.a (view p s).read64 := by
  rw [← show loadWord p s = (view p s).read64 from funext (readView _ _)]
  exact e.inputs


theorem enter (e : Boundary c p s) :
    ∃ t, Segment c.base c.caller s (leadEvents c) t ∧ At c p s t (c.base+24) ∧
      Untouched c.a (view p s) (view p t) ∧
      t.regs.get? .x10 = some (c.a.state) ∧ t.regs.get? .x11 = some (c.a.input) ∧
      t.regs.get? .x12 = some (c.a.actions) ∧ t.regs.get? .x13 = some (c.a.now) := by
  have entry : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero,e.pc]
  have l : Live c p s s 0 := ⟨Stable.refl p s,e.image,entry⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack :=
    (prepare_read (by decide : Register.x2 ≠ .nextPC)).trans e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-32#12) input
  have adjust : c.stack + (-32#12).signExtend 64 = c.frame := by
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
  have arg10 : m1.regs.get? .x10 = some c.a.state := by
    simp (disch := decide) only [m1,advance_other,e.state]
  have arg11 : m1.regs.get? .x11 = some c.a.input := by
    simp (disch := decide) only [m1,advance_other,e.input]
  have arg12 : m1.regs.get? .x12 = some c.a.actions := by
    simp (disch := decide) only [m1,advance_other,e.actions]
  have arg13 : m1.regs.get? .x13 = some c.a.now := by
    simp (disch := decide) only [m1,advance_other,e.now]
  have p1_2 : m1.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m1,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have p1_1 : m1.regs.get? .x1 = some (c.caller) := by
    simp (disch := decide) only [m1,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have ok1 : c.writable (c.frame+8) := (.inl ⟨8,by decide,by decide,by decide,rfl⟩)
  let m2 := storeAdvanced p c.base 1 m1 (c.frame+8) (c.caller)
  obtain ⟨h1,l2⟩ := l1.store (j:=2) (ptr:=c.frame) (a:=c.frame+8) (word:=c.caller) e
    (.Regidx 1) (.Regidx 2) 8 rfl ok1 (e.writeAligned _ ok1) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p1_2)) (read_x1 _ _ ((prepare_read (by decide)).trans p1_1)) rfl
  have r1 : Recorded c (event c.base 1 (some (c.frame+8,8))) m1 m2 := by
    apply h1.recorded
    change event c.base 1 ((m1.regs.get? .x2).map fun a => (a+8#64,8)) = _
    rw [p1_2]; rfl
  have f2 : Same c p s m2 := store_frame e f1 ok1
  have u2 : Untouched c.a (view p s) (view p m2) := by
    rw [show view p m2 = _ from store_view e c.base 1 m1 (c.frame+8) (c.caller)]
    exact u1.trans (localUntouched e _ ⟨8,by decide,by decide,by decide,rfl⟩ _)
  have p2_11 : m2.regs.get? .x11 = some (c.a.input) := by
    simp (disch := decide) only [m2,m1,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have ok2 : c.access (c.a.input) 8 := ⟨rfl,.inr .selected⟩
  have value2 : loadWord p m2 (c.a.input) = word (offset c.a.q) := by
    rw [readView]
    exact (Unchanged.whole (p:=c.a.input) (m:=view p s) (t:=view p m2)
      (fun x hx => u2 x (Args.readable e.geometry .selected hx))).trans (initialData e).selected
  let m3 := advanceRegister c.base 2 m2 .x14 (word (offset c.a.q))
  obtain ⟨h2,l3⟩ := l2.load (j:=3) (ptr:=c.a.input) (a:=c.a.input) (word:=word (offset c.a.q)) e
    (.Regidx 11) (.Regidx 14) 0 .x14 id rfl ok2 (e.readAligned _ _ ok2) (by change c.a.input + 0#64 = _; simp)
    (reg11 _ _ ((prepare_read (by decide)).trans p2_11)) value2 put14 rfl (by decide) rfl
  have r2 : Recorded c (event c.base 2 (some (c.a.input,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x11).map fun a => (a+0#64,8)) = _
    rw [p2_11]; simp
  have f3 : Same c p s m3 := fun x hx outside => f2 x hx outside
  have u3 : Untouched c.a (view p s) (view p m3) := u2
  have ex3 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 3 m3) _ (.Regidx 0) (.Regidx 15) .ADDI (0#64) 7
    rfl (put15 _ _)
  let m4 := advanceRegister c.base 3 m3 .x15 (7#64)
  obtain ⟨h3,l4⟩ := l3.writeReg (j:=4) e .x15 (7#64) rfl (by decide) rfl ex3
  have r3 : Recorded c (event c.base 3) m3 m4 := h3.recorded rfl
  have f4 : Same c p s m4 := fun x hx outside => f3 x hx outside
  have u4 : Untouched c.a (view p s) (view p m4) := u3
  have p4_2 : m4.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have p4_15 : m4.regs.get? .x15 = some (7#64) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have ok4 : c.writable (c.frame+16) := (.inl ⟨16,by decide,by decide,by decide,rfl⟩)
  let m5 := storeAdvanced p c.base 4 m4 (c.frame+16) (7#64)
  obtain ⟨h4,l5⟩ := l4.store (j:=5) (ptr:=c.frame) (a:=c.frame+16) (word:=7#64) e
    (.Regidx 15) (.Regidx 2) 16 rfl ok4 (e.writeAligned _ ok4) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p4_2)) (reg15 _ _ ((prepare_read (by decide)).trans p4_15)) rfl
  have r4 : Recorded c (event c.base 4 (some (c.frame+16,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p4_2]; rfl
  have f5 : Same c p s m5 := store_frame e f4 ok4
  have u5 : Untouched c.a (view p s) (view p m5) := by
    rw [show view p m5 = _ from store_view e c.base 4 m4 (c.frame+16) (7#64)]
    exact u4.trans (localUntouched e _ ⟨16,by decide,by decide,by decide,rfl⟩ _)
  have p5_2 : m5.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have p5_14 : m5.regs.get? .x14 = some (word (offset c.a.q)) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have ok5 : c.writable (c.frame+24) := (.inl ⟨24,by decide,by decide,by decide,rfl⟩)
  let m6 := storeAdvanced p c.base 5 m5 (c.frame+24) (word (offset c.a.q))
  obtain ⟨h5,l6⟩ := l5.store (j:=6) (ptr:=c.frame) (a:=c.frame+24) (word:=word (offset c.a.q)) e
    (.Regidx 14) (.Regidx 2) 24 rfl ok5 (e.writeAligned _ ok5) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p5_2)) (reg14 _ _ ((prepare_read (by decide)).trans p5_14)) rfl
  have r5 : Recorded c (event c.base 5 (some (c.frame+24,8))) m5 m6 := by
    apply h5.recorded
    change event c.base 5 ((m5.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p5_2]; rfl
  have f6 : Same c p s m6 := store_frame e f5 ok5
  have u6 : Untouched c.a (view p s) (view p m6) := by
    rw [show view p m6 = _ from store_view e c.base 5 m5 (c.frame+24) (word (offset c.a.q))]
    exact u5.trans (localUntouched e _ ⟨24,by decide,by decide,by decide,rfl⟩ _)
  have hs : Slots c s (view p m6) := by
    simp only [m6,m5,m4,m3,m2,store_view e,kept_view]
    refine ⟨?_ ,?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+24) (c.frame+8) _ ⟨24,by decide,by decide,by decide,rfl⟩ ⟨8,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+16) (c.frame+8) _ ⟨16,by decide,by decide,by decide,rfl⟩ ⟨8,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedHere]
    · rw [savedWord e _ (c.frame+24) (c.frame+16) _ ⟨24,by decide,by decide,by decide,rfl⟩ ⟨16,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedHere]
    · rw [savedHere]
  refine ⟨m6,(r0 (r1 (r2 (r3 (r4 (r5 (.done _))))))),⟨⟨l6.stable,f6,hs⟩,l6.pc,?_⟩,u6,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]

end Libp2p.MuxError.RISCV64
