import Models.ConnTeardownRISCV64Events
import Proofs.ConnTeardownRISCV64Begin
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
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
    ∃ t, Segment c.base c.caller s (leadEvents c) t ∧ At c p s t (c.base+40) ∧
      Untouched c.a (view p s) (view p t) := by
  have entry : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero,e.pc]
  have l : Live c p s s 0 := ⟨Stable.refl p s,e.image,entry⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack :=
    (prepare_read (by decide : Register.x2 ≠ .nextPC)).trans e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-240#12) input
  have adjust : c.stack + (-240#12).signExtend 64 = c.frame := by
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
  have p2_2 : m2.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m2,m1,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have p2_10 : m2.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m2,m1,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have ok2 : c.writable (c.frame+16) := (.inl ⟨16,by decide,by decide,by decide,rfl⟩)
  let m3 := storeAdvanced p c.base 2 m2 (c.frame+16) (c.a.state)
  obtain ⟨h2,l3⟩ := l2.store (j:=3) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 10) (.Regidx 2) 16 rfl ok2 (e.writeAligned _ ok2) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p2_2)) (reg10 _ _ ((prepare_read (by decide)).trans p2_10)) rfl
  have r2 : Recorded c (event c.base 2 (some (c.frame+16,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p2_2]; rfl
  have f3 : Same c p s m3 := store_frame e f2 ok2
  have u3 : Untouched c.a (view p s) (view p m3) := by
    rw [show view p m3 = _ from store_view e c.base 2 m2 (c.frame+16) (c.a.state)]
    exact u2.trans (localUntouched e _ ⟨16,by decide,by decide,by decide,rfl⟩ _)
  have p3_2 : m3.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m3,m2,m1,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have p3_12 : m3.regs.get? .x12 = some (c.a.actions) := by
    simp (disch := decide) only [m3,m2,m1,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have ok3 : c.writable (c.frame+24) := (.inl ⟨24,by decide,by decide,by decide,rfl⟩)
  let m4 := storeAdvanced p c.base 3 m3 (c.frame+24) (c.a.actions)
  obtain ⟨h3,l4⟩ := l3.store (j:=4) (ptr:=c.frame) (a:=c.frame+24) (word:=c.a.actions) e
    (.Regidx 12) (.Regidx 2) 24 rfl ok3 (e.writeAligned _ ok3) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p3_2)) (reg12 _ _ ((prepare_read (by decide)).trans p3_12)) rfl
  have r3 : Recorded c (event c.base 3 (some (c.frame+24,8))) m3 m4 := by
    apply h3.recorded
    change event c.base 3 ((m3.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p3_2]; rfl
  have f4 : Same c p s m4 := store_frame e f3 ok3
  have u4 : Untouched c.a (view p s) (view p m4) := by
    rw [show view p m4 = _ from store_view e c.base 3 m3 (c.frame+24) (c.a.actions)]
    exact u3.trans (localUntouched e _ ⟨24,by decide,by decide,by decide,rfl⟩ _)
  have p4_13 : m4.regs.get? .x13 = some (c.a.now) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have ok4 : c.access (c.a.now) 8 := ⟨rfl,.inr .now⟩
  have value4 : loadWord p m4 (c.a.now) = c.a.q.now := by
    rw [readView]
    exact (Unchanged.whole (p:=c.a.now) (m:=view p s) (t:=view p m4)
      (fun x hx => u4 x (Args.readable e.geometry .now hx))).trans (initialData e).now
  let m5 := advanceRegister c.base 4 m4 .x13 (c.a.q.now)
  obtain ⟨h4,l5⟩ := l4.load (j:=5) (ptr:=c.a.now) (a:=c.a.now) (word:=c.a.q.now) e
    (.Regidx 13) (.Regidx 13) 0 .x13 id rfl ok4 (e.readAligned _ _ ok4) (by change c.a.now + 0#64 = _; simp)
    (reg13 _ _ ((prepare_read (by decide)).trans p4_13)) value4 put13 rfl (by decide) rfl
  have r4 : Recorded c (event c.base 4 (some (c.a.now,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x13).map fun a => (a+0#64,8)) = _
    rw [p4_13]; simp
  have f5 : Same c p s m5 := fun x hx outside => f4 x hx outside
  have u5 : Untouched c.a (view p s) (view p m5) := u4
  have p5_2 : m5.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have p5_13 : m5.regs.get? .x13 = some (c.a.q.now) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have ok5 : c.writable (c.frame+32) := (.inl ⟨32,by decide,by decide,by decide,rfl⟩)
  let m6 := storeAdvanced p c.base 5 m5 (c.frame+32) (c.a.q.now)
  obtain ⟨h5,l6⟩ := l5.store (j:=6) (ptr:=c.frame) (a:=c.frame+32) (word:=c.a.q.now) e
    (.Regidx 13) (.Regidx 2) 32 rfl ok5 (e.writeAligned _ ok5) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p5_2)) (reg13 _ _ ((prepare_read (by decide)).trans p5_13)) rfl
  have r5 : Recorded c (event c.base 5 (some (c.frame+32,8))) m5 m6 := by
    apply h5.recorded
    change event c.base 5 ((m5.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p5_2]; rfl
  have f6 : Same c p s m6 := store_frame e f5 ok5
  have u6 : Untouched c.a (view p s) (view p m6) := by
    rw [show view p m6 = _ from store_view e c.base 5 m5 (c.frame+32) (c.a.q.now)]
    exact u5.trans (localUntouched e _ ⟨32,by decide,by decide,by decide,rfl⟩ _)
  have p6_11 : m6.regs.get? .x11 = some (c.a.input) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have ok6 : c.access (c.a.input) 8 := ⟨rfl,.inr .input⟩
  have value6 : loadWord p m6 (c.a.input) = c.a.q.reason := by
    rw [readView]
    exact (Unchanged.whole (p:=c.a.input) (m:=view p s) (t:=view p m6)
      (fun x hx => u6 x (Args.readable e.geometry .input hx))).trans (initialData e).reason
  let m7 := advanceRegister c.base 6 m6 .x14 (c.a.q.reason)
  obtain ⟨h6,l7⟩ := l6.load (j:=7) (ptr:=c.a.input) (a:=c.a.input) (word:=c.a.q.reason) e
    (.Regidx 11) (.Regidx 14) 0 .x14 id rfl ok6 (e.readAligned _ _ ok6) (by change c.a.input + 0#64 = _; simp)
    (reg11 _ _ ((prepare_read (by decide)).trans p6_11)) value6 put14 rfl (by decide) rfl
  have r6 : Recorded c (event c.base 6 (some (c.a.input,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x11).map fun a => (a+0#64,8)) = _
    rw [p6_11]; simp
  have f7 : Same c p s m7 := fun x hx outside => f6 x hx outside
  have u7 : Untouched c.a (view p s) (view p m7) := u6
  have p7_2 : m7.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have p7_14 : m7.regs.get? .x14 = some (c.a.q.reason) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have ok7 : c.writable (c.frame+40) := (.inl ⟨40,by decide,by decide,by decide,rfl⟩)
  let m8 := storeAdvanced p c.base 7 m7 (c.frame+40) (c.a.q.reason)
  obtain ⟨h7,l8⟩ := l7.store (j:=8) (ptr:=c.frame) (a:=c.frame+40) (word:=c.a.q.reason) e
    (.Regidx 14) (.Regidx 2) 40 rfl ok7 (e.writeAligned _ ok7) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p7_2)) (reg14 _ _ ((prepare_read (by decide)).trans p7_14)) rfl
  have r7 : Recorded c (event c.base 7 (some (c.frame+40,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x2).map fun a => (a+40#64,8)) = _
    rw [p7_2]; rfl
  have f8 : Same c p s m8 := store_frame e f7 ok7
  have u8 : Untouched c.a (view p s) (view p m8) := by
    rw [show view p m8 = _ from store_view e c.base 7 m7 (c.frame+40) (c.a.q.reason)]
    exact u7.trans (localUntouched e _ ⟨40,by decide,by decide,by decide,rfl⟩ _)
  have p8_11 : m8.regs.get? .x11 = some (c.a.input) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have ok8 : c.access (c.a.input+8) 8 := ⟨rfl,.inr .offset⟩
  have value8 : loadWord p m8 (c.a.input+8) = word (conn c.a.q) := by
    rw [readView]
    exact (Unchanged.whole (p:=c.a.input+8) (m:=view p s) (t:=view p m8)
      (fun x hx => u8 x (Args.readable e.geometry .offset hx))).trans (initialData e).offset
  let m9 := advanceRegister c.base 8 m8 .x14 (word (conn c.a.q))
  obtain ⟨h8,l9⟩ := l8.load (j:=9) (ptr:=c.a.input) (a:=c.a.input+8) (word:=word (conn c.a.q)) e
    (.Regidx 11) (.Regidx 14) 8 .x14 id rfl ok8 (e.readAligned _ _ ok8) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p8_11)) value8 put14 rfl (by decide) rfl
  have r8 : Recorded c (event c.base 8 (some (c.a.input+8,8))) m8 m9 := by
    apply h8.recorded
    change event c.base 8 ((m8.regs.get? .x11).map fun a => (a+8#64,8)) = _
    rw [p8_11]; rfl
  have f9 : Same c p s m9 := fun x hx outside => f8 x hx outside
  have u9 : Untouched c.a (view p s) (view p m9) := u8
  have p9_2 : m9.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have p9_14 : m9.regs.get? .x14 = some (word (conn c.a.q)) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have ok9 : c.writable (c.frame+48) := (.inl ⟨48,by decide,by decide,by decide,rfl⟩)
  let m10 := storeAdvanced p c.base 9 m9 (c.frame+48) (word (conn c.a.q))
  obtain ⟨h9,l10⟩ := l9.store (j:=10) (ptr:=c.frame) (a:=c.frame+48) (word:=word (conn c.a.q)) e
    (.Regidx 14) (.Regidx 2) 48 rfl ok9 (e.writeAligned _ ok9) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p9_2)) (reg14 _ _ ((prepare_read (by decide)).trans p9_14)) rfl
  have r9 : Recorded c (event c.base 9 (some (c.frame+48,8))) m9 m10 := by
    apply h9.recorded
    change event c.base 9 ((m9.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p9_2]; rfl
  have f10 : Same c p s m10 := store_frame e f9 ok9
  have u10 : Untouched c.a (view p s) (view p m10) := by
    rw [show view p m10 = _ from store_view e c.base 9 m9 (c.frame+48) (word (conn c.a.q))]
    exact u9.trans (localUntouched e _ ⟨48,by decide,by decide,by decide,rfl⟩ _)
  have hs : Slots c s (view p m10) := by
    simp only [m10,m9,m8,m7,m6,m5,m4,m3,m2,store_view e,kept_view]
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+48) (c.frame+8) _ ⟨48,by decide,by decide,by decide,rfl⟩ ⟨8,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+40) (c.frame+8) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨8,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+32) (c.frame+8) _ ⟨32,by decide,by decide,by decide,rfl⟩ ⟨8,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+24) (c.frame+8) _ ⟨24,by decide,by decide,by decide,rfl⟩ ⟨8,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+16) (c.frame+8) _ ⟨16,by decide,by decide,by decide,rfl⟩ ⟨8,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedHere]
    · rw [savedWord e _ (c.frame+48) (c.frame+16) _ ⟨48,by decide,by decide,by decide,rfl⟩ ⟨16,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+40) (c.frame+16) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨16,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+32) (c.frame+16) _ ⟨32,by decide,by decide,by decide,rfl⟩ ⟨16,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+24) (c.frame+16) _ ⟨24,by decide,by decide,by decide,rfl⟩ ⟨16,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedHere]
    · rw [savedWord e _ (c.frame+48) (c.frame+24) _ ⟨48,by decide,by decide,by decide,rfl⟩ ⟨24,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+40) (c.frame+24) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨24,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+32) (c.frame+24) _ ⟨32,by decide,by decide,by decide,rfl⟩ ⟨24,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedHere]
    · rw [savedWord e _ (c.frame+48) (c.frame+32) _ ⟨48,by decide,by decide,by decide,rfl⟩ ⟨32,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+40) (c.frame+32) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨32,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedHere]
    · rw [savedWord e _ (c.frame+48) (c.frame+40) _ ⟨48,by decide,by decide,by decide,rfl⟩ ⟨40,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedHere]
    · rw [savedHere]
  refine ⟨m10,(r0 (r1 (r2 (r3 (r4 (r5 (r6 (r7 (r8 (r9 (.done _))))))))))),⟨⟨l10.stable,f10,hs⟩,l10.pc,?_⟩,u10⟩
  simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]

end Libp2p.ConnTeardown.RISCV64
