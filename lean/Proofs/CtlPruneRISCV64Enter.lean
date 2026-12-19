import Models.CtlPruneRISCV64Parse
import Proofs.CtlPruneRISCV64Begin
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

open MplexHeader.RISCV64 (execute_stack_adjust)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
structure Cursor (c : Call) (p : Mapping) (s t : Machine) (pos : Nat) (f : Fields) : Prop extends
    At c p s t (c.base+60) pos f where
  fresh : Inputs c.a (view p t).read64 (view p t).read8

theorem initialData (e : Boundary c p s) : Inputs c.a (view p s).read64 (view p s).read8 := by
  rw [← show loadWord p s = (view p s).read64 from funext (readView _ _)]
  exact e.inputs

theorem enter (e : Boundary c p s) :
    ∃ t, Segment c.base c.caller s (leadEvents c) t ∧ Cursor c p s t 0 (initial c.a.q) := by
  have entry : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero,e.pc]
  have l : Live c p s s 0 := ⟨MeshRemove.RISCV64.Stable.refl p s,e.image,entry⟩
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
  have arg11 : m1.regs.get? .x11 = some c.a.request := by
    simp (disch := decide) only [m1,advance_other,e.request]
  have arg12 : m1.regs.get? .x12 = some c.a.topics := by
    simp (disch := decide) only [m1,advance_other,e.topics]
  have arg13 : m1.regs.get? .x13 = some c.a.cells := by
    simp (disch := decide) only [m1,advance_other,e.cells]
  have p1_2 : m1.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have p1_1 : m1.regs.get? .x1 = some (c.caller) := by
    simp (disch := decide) only [advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have ok1 : c.writable (c.frame+8) := (.inl (.inl rfl))
  let m2 := storeAdvanced p c.base 1 m1 (c.frame+8) (c.caller)
  obtain ⟨h1,l2⟩ := l1.store (j:=2) (ptr:=c.frame) (a:=c.frame+8) (word:=c.caller) e
    (.Regidx 1) (.Regidx 2) 8 rfl ok1 (e.writeAligned _ ok1) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p1_2)) (read_x1 _ _ ((prepare_read (by decide)).trans p1_1)) rfl
  have r1 : Recorded c (event c.base 1 (some (c.frame+8,8))) m1 m2 := by
    apply h1.recorded
    change event c.base 1 ((m1.regs.get? .x2).map fun a => (a+8#64,8)) = _
    rw [p1_2]; rfl
  have f2 : Same c p s m2 := store_frame (t:=m1) (b:=c.base) (i:=1) (v:=c.caller) e f1 ok1
  have u2 : Untouched c.a (view p s) (view p m2) := by
    simp only [m2,store_view e]
    exact u1.trans (localUntouched (x := c.frame+8) e _ (.inl rfl) _)
  have p2_2 : m2.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have p2_11 : m2.regs.get? .x11 = some (c.a.request) := by
    simp (disch := decide) only [m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have ok2 : c.writable (c.frame+16) := (.inl (.inr (.inl rfl)))
  let m3 := storeAdvanced p c.base 2 m2 (c.frame+16) (c.a.request)
  obtain ⟨h2,l3⟩ := l2.store (j:=3) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.request) e
    (.Regidx 11) (.Regidx 2) 16 rfl ok2 (e.writeAligned _ ok2) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p2_2)) (reg11 _ _ ((prepare_read (by decide)).trans p2_11)) rfl
  have r2 : Recorded c (event c.base 2 (some (c.frame+16,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p2_2]; rfl
  have f3 : Same c p s m3 := store_frame (t:=m2) (b:=c.base) (i:=2) (v:=c.a.request) e f2 ok2
  have u3 : Untouched c.a (view p s) (view p m3) := by
    simp only [m3,store_view e]
    exact u2.trans (localUntouched (x := c.frame+16) e _ (.inr (.inl rfl)) _)
  have p3_2 : m3.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have p3_12 : m3.regs.get? .x12 = some (c.a.topics) := by
    simp (disch := decide) only [m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have ok3 : c.writable (c.frame+24) := (.inl (.inr (.inr (.inl rfl))))
  let m4 := storeAdvanced p c.base 3 m3 (c.frame+24) (c.a.topics)
  obtain ⟨h3,l4⟩ := l3.store (j:=4) (ptr:=c.frame) (a:=c.frame+24) (word:=c.a.topics) e
    (.Regidx 12) (.Regidx 2) 24 rfl ok3 (e.writeAligned _ ok3) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p3_2)) (reg12 _ _ ((prepare_read (by decide)).trans p3_12)) rfl
  have r3 : Recorded c (event c.base 3 (some (c.frame+24,8))) m3 m4 := by
    apply h3.recorded
    change event c.base 3 ((m3.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p3_2]; rfl
  have f4 : Same c p s m4 := store_frame (t:=m3) (b:=c.base) (i:=3) (v:=c.a.topics) e f3 ok3
  have u4 : Untouched c.a (view p s) (view p m4) := by
    simp only [m4,store_view e]
    exact u3.trans (localUntouched (x := c.frame+24) e _ (.inr (.inr (.inl rfl))) _)
  have p4_2 : m4.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have p4_13 : m4.regs.get? .x13 = some (c.a.cells) := by
    simp (disch := decide) only [m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have ok4 : c.writable (c.frame+32) := (.inl (.inr (.inr (.inr (.inl rfl)))))
  let m5 := storeAdvanced p c.base 4 m4 (c.frame+32) (c.a.cells)
  obtain ⟨h4,l5⟩ := l4.store (j:=5) (ptr:=c.frame) (a:=c.frame+32) (word:=c.a.cells) e
    (.Regidx 13) (.Regidx 2) 32 rfl ok4 (e.writeAligned _ ok4) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p4_2)) (reg13 _ _ ((prepare_read (by decide)).trans p4_13)) rfl
  have r4 : Recorded c (event c.base 4 (some (c.frame+32,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p4_2]; rfl
  have f5 : Same c p s m5 := store_frame (t:=m4) (b:=c.base) (i:=4) (v:=c.a.cells) e f4 ok4
  have u5 : Untouched c.a (view p s) (view p m5) := by
    simp only [m5,store_view e]
    exact u4.trans (localUntouched (x := c.frame+32) e _ (.inr (.inr (.inr (.inl rfl)))) _)
  have p5_11 : m5.regs.get? .x11 = some (c.a.request) := by
    simp (disch := decide) only [m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have ok5 : c.access (c.a.request) 8 := (.inl ⟨rfl,(.inr (.inl rfl))⟩)
  have value5 : loadWord p m5 (c.a.request) = word c.a.q.offset := by
    rw [readView]; exact (u5.header (initialData e).header).1
  let m6 := advanceRegister c.base 5 m5 .x14 (word c.a.q.offset)
  obtain ⟨h5,l6⟩ := l5.load (j:=6) (ptr:=c.a.request) (a:=c.a.request) (word:=word c.a.q.offset) e
    (.Regidx 11) (.Regidx 14) 0 .x14 id rfl ok5 (e.readAligned _ _ ok5) (by change c.a.request + 0#64 = _; simp)
    (reg11 _ _ ((prepare_read (by decide)).trans p5_11)) value5 put14 rfl (by decide) rfl
  have r5 : Recorded c (event c.base 5 (some (c.a.request,8))) m5 m6 := by
    apply h5.recorded
    change event c.base 5 ((m5.regs.get? .x11).map fun a => (a+0#64,8)) = _
    rw [p5_11]; simp
  have f6 : Same c p s m6 := f5
  have u6 : Untouched c.a (view p s) (view p m6) := u5
  have p6_10 : m6.regs.get? .x10 = some (c.a.input) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have p6_14 : m6.regs.get? .x14 = some (word c.a.q.offset) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have ex6 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 6 m6) _ (.Regidx 10) (.Regidx 14) (.Regidx 14) .ADD (c.a.input) (word c.a.q.offset)
    (reg10 _ _ ((prepare_read (by decide)).trans p6_10)) (reg14 _ _ ((prepare_read (by decide)).trans p6_14)) (put14 _ _)
  let m7 := advanceRegister c.base 6 m6 .x14 (c.a.source)
  obtain ⟨h6,l7⟩ := l6.writeReg (j:=7) e .x14 (c.a.source) rfl (by decide) rfl ex6
  have r6 : Recorded c (event c.base 6) m6 m7 := h6.recorded rfl
  have f7 : Same c p s m7 := f6
  have u7 : Untouched c.a (view p s) (view p m7) := u6
  have p7_2 : m7.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have p7_14 : m7.regs.get? .x14 = some (c.a.source) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have ok7 : c.writable (c.frame+40) := (.inl (.inr (.inr (.inr (.inr (.inl rfl))))))
  let m8 := storeAdvanced p c.base 7 m7 (c.frame+40) (c.a.source)
  obtain ⟨h7,l8⟩ := l7.store (j:=8) (ptr:=c.frame) (a:=c.frame+40) (word:=c.a.source) e
    (.Regidx 14) (.Regidx 2) 40 rfl ok7 (e.writeAligned _ ok7) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p7_2)) (reg14 _ _ ((prepare_read (by decide)).trans p7_14)) rfl
  have r7 : Recorded c (event c.base 7 (some (c.frame+40,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x2).map fun a => (a+40#64,8)) = _
    rw [p7_2]; rfl
  have f8 : Same c p s m8 := store_frame (t:=m7) (b:=c.base) (i:=7) (v:=c.a.source) e f7 ok7
  have u8 : Untouched c.a (view p s) (view p m8) := by
    simp only [m8,store_view e]
    exact u7.trans (localUntouched (x := c.frame+40) e _ (.inr (.inr (.inr (.inr (.inl rfl))))) _)
  have p8_11 : m8.regs.get? .x11 = some (c.a.request) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have ok8 : c.access (c.a.request+8) 8 := (.inl ⟨rfl,(.inr (.inr (.inl rfl)))⟩)
  have value8 : loadWord p m8 (c.a.request+8) = word c.a.q.input.length := by
    rw [readView]; exact (u8.header (initialData e).header).2.1
  let m9 := advanceRegister c.base 8 m8 .x15 (word c.a.q.input.length)
  obtain ⟨h8,l9⟩ := l8.load (j:=9) (ptr:=c.a.request) (a:=c.a.request+8) (word:=word c.a.q.input.length) e
    (.Regidx 11) (.Regidx 15) 8 .x15 id rfl ok8 (e.readAligned _ _ ok8) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p8_11)) value8 put15 rfl (by decide) rfl
  have r8 : Recorded c (event c.base 8 (some (c.a.request+8,8))) m8 m9 := by
    apply h8.recorded
    change event c.base 8 ((m8.regs.get? .x11).map fun a => (a+8#64,8)) = _
    rw [p8_11]; rfl
  have f9 : Same c p s m9 := f8
  have u9 : Untouched c.a (view p s) (view p m9) := u8
  have p9_2 : m9.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have p9_15 : m9.regs.get? .x15 = some (word c.a.q.input.length) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have ok9 : c.writable (c.frame+48) := (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  let m10 := storeAdvanced p c.base 9 m9 (c.frame+48) (word c.a.q.input.length)
  obtain ⟨h9,l10⟩ := l9.store (j:=10) (ptr:=c.frame) (a:=c.frame+48) (word:=word c.a.q.input.length) e
    (.Regidx 15) (.Regidx 2) 48 rfl ok9 (e.writeAligned _ ok9) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p9_2)) (reg15 _ _ ((prepare_read (by decide)).trans p9_15)) rfl
  have r9 : Recorded c (event c.base 9 (some (c.frame+48,8))) m9 m10 := by
    apply h9.recorded
    change event c.base 9 ((m9.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p9_2]; rfl
  have f10 : Same c p s m10 := store_frame (t:=m9) (b:=c.base) (i:=9) (v:=word c.a.q.input.length) e f9 ok9
  have u10 : Untouched c.a (view p s) (view p m10) := by
    simp only [m10,store_view e]
    exact u9.trans (localUntouched (x := c.frame+48) e _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) _)
  have p10_2 : m10.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have ok10 : c.writable (c.frame+56) := (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  let m11 := storeAdvanced p c.base 10 m10 (c.frame+56) (0)
  obtain ⟨h10,l11⟩ := l10.store (j:=11) (ptr:=c.frame) (a:=c.frame+56) (word:=0) e
    (.Regidx 0) (.Regidx 2) 56 rfl ok10 (e.writeAligned _ ok10) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p10_2)) rfl rfl
  have r10 : Recorded c (event c.base 10 (some (c.frame+56,8))) m10 m11 := by
    apply h10.recorded
    change event c.base 10 ((m10.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p10_2]; rfl
  have f11 : Same c p s m11 := store_frame (t:=m10) (b:=c.base) (i:=10) (v:=0) e f10 ok10
  have u11 : Untouched c.a (view p s) (view p m11) := by
    simp only [m11,store_view e]
    exact u10.trans (localUntouched (x := c.frame+56) e _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) _)
  have ex11 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 11 m11) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 4095
    rfl (put16 _ _)
  let m12 := advanceRegister c.base 11 m11 .x16 (-1)
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=12) e .x16 (-1) rfl (by decide) rfl ex11
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  have f12 : Same c p s m12 := f11
  have u12 : Untouched c.a (view p s) (view p m12) := u11
  have p12_2 : m12.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have p12_16 : m12.regs.get? .x16 = some (-1) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have ok12 : c.writable (c.frame+64) := (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  let m13 := storeAdvanced p c.base 12 m12 (c.frame+64) (-1)
  obtain ⟨h12,l13⟩ := l12.store (j:=13) (ptr:=c.frame) (a:=c.frame+64) (word:=-1) e
    (.Regidx 16) (.Regidx 2) 64 rfl ok12 (e.writeAligned _ ok12) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p12_2)) (reg16 _ _ ((prepare_read (by decide)).trans p12_16)) rfl
  have r12 : Recorded c (event c.base 12 (some (c.frame+64,8))) m12 m13 := by
    apply h12.recorded
    change event c.base 12 ((m12.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p12_2]; rfl
  have f13 : Same c p s m13 := store_frame (t:=m12) (b:=c.base) (i:=12) (v:=-1) e f12 ok12
  have u13 : Untouched c.a (view p s) (view p m13) := by
    simp only [m13,store_view e]
    exact u12.trans (localUntouched (x := c.frame+64) e _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) _)
  have p13_11 : m13.regs.get? .x11 = some (c.a.request) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have ok13 : c.access (c.a.request+24) 8 := (.inl ⟨rfl,(.inr (.inr (.inr (.inr (.inl rfl)))))⟩)
  have value13 : loadWord p m13 (c.a.request+24) = c.a.q.defaultMs := by
    rw [readView]; exact (u13.header (initialData e).header).2.2.2.1
  let m14 := advanceRegister c.base 13 m13 .x16 (c.a.q.defaultMs)
  obtain ⟨h13,l14⟩ := l13.load (j:=14) (ptr:=c.a.request) (a:=c.a.request+24) (word:=c.a.q.defaultMs) e
    (.Regidx 11) (.Regidx 16) 24 .x16 id rfl ok13 (e.readAligned _ _ ok13) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p13_11)) value13 put16 rfl (by decide) rfl
  have r13 : Recorded c (event c.base 13 (some (c.a.request+24,8))) m13 m14 := by
    apply h13.recorded
    change event c.base 13 ((m13.regs.get? .x11).map fun a => (a+24#64,8)) = _
    rw [p13_11]; rfl
  have f14 : Same c p s m14 := f13
  have u14 : Untouched c.a (view p s) (view p m14) := u13
  have p14_2 : m14.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have p14_16 : m14.regs.get? .x16 = some (c.a.q.defaultMs) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13]
  have ok14 : c.writable (c.frame+72) := (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  let m15 := storeAdvanced p c.base 14 m14 (c.frame+72) (c.a.q.defaultMs)
  obtain ⟨h14,l15⟩ := l14.store (j:=15) (ptr:=c.frame) (a:=c.frame+72) (word:=c.a.q.defaultMs) e
    (.Regidx 16) (.Regidx 2) 72 rfl ok14 (e.writeAligned _ ok14) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p14_2)) (reg16 _ _ ((prepare_read (by decide)).trans p14_16)) rfl
  have r14 : Recorded c (event c.base 14 (some (c.frame+72,8))) m14 m15 := by
    apply h14.recorded
    change event c.base 14 ((m14.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p14_2]; rfl
  have f15 : Same c p s m15 := store_frame (t:=m14) (b:=c.base) (i:=14) (v:=c.a.q.defaultMs) e f14 ok14
  have u15 : Untouched c.a (view p s) (view p m15) := by
    simp only [m15,store_view e]
    exact u14.trans (localUntouched (x := c.frame+72) e _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) _)
  have saved : Slots c s (view p m15) 0 (initial c.a.q) := by
    simp only [m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,store_view e,kept_view]
    exact savedWords e _
  refine ⟨m15,?_,⟨⟨⟨l15.stable,f15,saved⟩,l15.pc,?_⟩,u15.inputs e.geometry (initialData e)⟩⟩
  · exact (r0 (r1 (r2 (r3 (r4 (r5 (r6 (r7 (r8 (r9 (r10 (r11 (r12 (r13 (r14 (.done _))))))))))))))))
  · simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp]

end Libp2p.CtlPrune.RISCV64
