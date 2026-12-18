import Proofs.QOpenedRISCV64Ranges
noncomputable section
namespace Libp2p.QOpened.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

open SeenFind (AtByte)

variable {m n h : Machine}


theorem stepSave (e : Boundary c p s)   :
    ∃ u, Segment c.base c.caller s (savePath c) u ∧ Live c p s u (if c.q.tag = 0#64 then 43 else 12) ∧
      u.mem = (saved c p s).mem ∧ u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x10 = some (c.state) ∧ u.regs.get? .x11 = some (c.request) ∧ u.regs.get? .x13 = some (c.q.tag) := by
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack := by
    rw [prepare_read (by decide)]; exact e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-128#12) input
  have adjust : c.stack + (-128#12).signExtend 64 = c.frame := by
    rw [Call.frame,BitVec.sub_eq_add_neg]; rfl
  rw [adjust] at ex
  let m1 := advanceRegister c.base 0 s .x2 c.frame
  obtain ⟨first,l1⟩ := l0.writeReg (j := 1) e .x2 c.frame rfl (by decide) rfl ex
  have r0 : Recorded c (event c.base 0) s m1 := first.recorded rfl
  have ptr1 : m1.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  have val1 : m1.regs.get? .x1 = some (c.caller) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  let m2 := storeAdvanced p c.base 1 m1 (c.frame+8) (c.caller)
  have ok1 : c.writable (c.frame+8) := (.inl ⟨8,by decide,by decide,rfl⟩ : c.writable (c.frame+8))
  obtain ⟨h1,l2⟩ := l1.store (j:=2) (word:=c.caller) (ptr:=c.frame) (a:=c.frame+8) e
    (.Regidx 1) (.Regidx 2) 8 rfl ok1 (alignWrite e ok1) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr1))
    (read_x1 _ _ ((prepare_read (by decide)).trans val1)) rfl
  have r1 : Recorded c (event c.base 1 (some (c.frame+8,8))) m1 m2 := by
    apply h1.recorded
    change event c.base 1 ((m1.regs.get? .x2).map (fun y => (y + (8#64),8))) = _
    rw [ptr1]; rfl
  have src2 : m2.regs.get? .x10 = some (c.request) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  have ex2 := Observed.RISCV64.execute_addi (prepared c.base 2 m2) _ (.Regidx 10) (.Regidx 13) 0 _
    (reg10 _ _ ((prepare_read (by decide)).trans src2)) (put13 _ _)
  let m3 := advanceRegister c.base 2 m2 .x13 (c.request+0#64)
  obtain ⟨h2,l3⟩ := l2.writeReg (j:=3) e .x13 (c.request+0#64) rfl (by decide) rfl ex2
  have r2 : Recorded c (event c.base 2) m2 m3 := h2.recorded rfl
  have src3 : m3.regs.get? .x11 = some (c.state) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  have ex3 := Observed.RISCV64.execute_addi (prepared c.base 3 m3) _ (.Regidx 11) (.Regidx 10) 0 _
    (reg11 _ _ ((prepare_read (by decide)).trans src3)) (put10 _ _)
  let m4 := advanceRegister c.base 3 m3 .x10 (c.state+0#64)
  obtain ⟨h3,l4⟩ := l3.writeReg (j:=4) e .x10 (c.state+0#64) rfl (by decide) rfl ex3
  have r3 : Recorded c (event c.base 3) m3 m4 := h3.recorded rfl
  have src4 : m4.regs.get? .x13 = some (c.request) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  have ex4 := Observed.RISCV64.execute_addi (prepared c.base 4 m4) _ (.Regidx 13) (.Regidx 11) 0 _
    (reg13 _ _ ((prepare_read (by decide)).trans src4)) (put11 _ _)
  let m5 := advanceRegister c.base 4 m4 .x11 (c.request+0#64)
  obtain ⟨h4,l5⟩ := l4.writeReg (j:=5) e .x11 (c.request+0#64) rfl (by decide) rfl ex4
  have r4 : Recorded c (event c.base 4) m4 m5 := h4.recorded rfl
  have ptr5 : m5.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  have val5 : m5.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  let m6 := storeAdvanced p c.base 5 m5 (c.frame+16) (c.state)
  have ok5 : c.writable (c.frame+16) := (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))
  obtain ⟨h5,l6⟩ := l5.store (j:=6) (word:=c.state) (ptr:=c.frame) (a:=c.frame+16) e
    (.Regidx 10) (.Regidx 2) 16 rfl ok5 (alignWrite e ok5) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr5))
    (reg10 _ _ ((prepare_read (by decide)).trans val5)) rfl
  have r5 : Recorded c (event c.base 5 (some (c.frame+16,8))) m5 m6 := by
    apply h5.recorded
    change event c.base 5 ((m5.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr5]; rfl
  have ptr6 : m6.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  have val6 : m6.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  let m7 := storeAdvanced p c.base 6 m6 (c.frame+24) (c.request)
  have ok6 : c.writable (c.frame+24) := (.inl ⟨24,by decide,by decide,rfl⟩ : c.writable (c.frame+24))
  obtain ⟨h6,l7⟩ := l6.store (j:=7) (word:=c.request) (ptr:=c.frame) (a:=c.frame+24) e
    (.Regidx 11) (.Regidx 2) 24 rfl ok6 (alignWrite e ok6) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr6))
    (reg11 _ _ ((prepare_read (by decide)).trans val6)) rfl
  have r6 : Recorded c (event c.base 6 (some (c.frame+24,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr6]; rfl
  have ptr7 : m7.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  have val7 : m7.regs.get? .x12 = some (c.actions) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  let m8 := storeAdvanced p c.base 7 m7 (c.frame+32) (c.actions)
  have ok7 : c.writable (c.frame+32) := (.inl ⟨32,by decide,by decide,rfl⟩ : c.writable (c.frame+32))
  obtain ⟨h7,l8⟩ := l7.store (j:=8) (word:=c.actions) (ptr:=c.frame) (a:=c.frame+32) e
    (.Regidx 12) (.Regidx 2) 32 rfl ok7 (alignWrite e ok7) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr7))
    (reg12 _ _ ((prepare_read (by decide)).trans val7)) rfl
  have r7 : Recorded c (event c.base 7 (some (c.frame+32,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr7]; rfl
  have st8 : Delta p c.rest (spills c p s) m8 := (Delta.refl p _ _).same rfl
  have ptr8 : m8.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  have ok8 : c.readable (c.request+16) 8 := ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩
  have read8 : loadWord p m8 (c.request+16) = c.q.wire := by
    exact (requestAt e (ownedChange e st8) 16 (by decide)).trans e.inputs.wire
  let m9 := advanceRegister c.base 8 m8 .x14 (c.q.wire)
  obtain ⟨h8,l9⟩ := l8.load (j:=9) (ptr:=c.request) (a:=c.request+16) (word:=c.q.wire) e
    (.Regidx 11) (.Regidx 14) 16 .x14 id rfl ok8 (alignRead e ok8) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr8))
    read8 put14 rfl (by decide) rfl
  have r8 : Recorded c (event c.base 8 (some (c.request+16,8))) m8 m9 := by
    apply h8.recorded
    change event c.base 8 ((m8.regs.get? .x11).map (fun y => (y + (16#64),8))) = _
    rw [ptr8]; rfl
  have ptr9 : m9.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  have val9 : m9.regs.get? .x14 = some (c.q.wire) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  let m10 := storeAdvanced p c.base 9 m9 (c.frame+40) (c.q.wire)
  have ok9 : c.writable (c.frame+40) := (.inl ⟨40,by decide,by decide,rfl⟩ : c.writable (c.frame+40))
  obtain ⟨h9,l10⟩ := l9.store (j:=10) (word:=c.q.wire) (ptr:=c.frame) (a:=c.frame+40) e
    (.Regidx 14) (.Regidx 2) 40 rfl ok9 (alignWrite e ok9) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr9))
    (reg14 _ _ ((prepare_read (by decide)).trans val9)) rfl
  have r9 : Recorded c (event c.base 9 (some (c.frame+40,8))) m9 m10 := by
    apply h9.recorded
    change event c.base 9 ((m9.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [ptr9]; rfl
  have st10 : Delta p c.rest (spills c p s) m10 := packet e (t:=m9) (st8.same rfl) 40 (by decide) (by decide) (by decide) (c.q.wire)
  have ptr10 : m10.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  have ok10 : c.readable (c.request+32) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (rfl)))))⟩
  have read10 : loadWord p m10 (c.request+32) = c.q.tag := by
    exact (requestAt e (ownedChange e st10) 32 (by decide)).trans e.inputs.tag
  let m11 := advanceRegister c.base 10 m10 .x13 (c.q.tag)
  obtain ⟨h10,l11⟩ := l10.load (j:=11) (ptr:=c.request) (a:=c.request+32) (word:=c.q.tag) e
    (.Regidx 11) (.Regidx 13) 32 .x13 id rfl ok10 (alignRead e ok10) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr10))
    read10 put13 rfl (by decide) rfl
  have r10 : Recorded c (event c.base 10 (some (c.request+32,8))) m10 m11 := by
    apply h10.recorded
    change event c.base 10 ((m10.regs.get? .x11).map (fun y => (y + (32#64),8))) = _
    rw [ptr10]; rfl
  have bl : m11.regs.get? .x13 = some (c.q.tag) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  let m12 := go c.base 11 43 m11 (c.q.tag = 0#64)
  obtain ⟨h11,l12⟩ := l11.choose (j:=43) (k:=12) e rfl (c.q.tag = 0#64) (branch11 e l11 bl)
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  refine ⟨m12,r0 (r1 (r2 (r3 (r4 (r5 (r6 (r7 (r8 (r9 (r10 (r11 (.done _)))))))))))),l12,(go_mem _ 11 43 m11 (c.q.tag = 0#64)).trans rfl,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl

end Libp2p.QOpened.RISCV64
