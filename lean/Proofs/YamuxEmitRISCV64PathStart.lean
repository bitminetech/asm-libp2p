import Proofs.YamuxEmitRISCV64Branch
import Proofs.GSRpcRISCV64Shifts
import Proofs.YamuxEmitRISCV64Words
noncomputable section
namespace Libp2p.YamuxEmit.RISCV64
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
variable {m n : Machine} {rs : List Record} {z : Spot}

theorem stackDifferent (x : Address) (i j : Nat) (hi : i+8 ≤ 176) (hj : j+8 ≤ 176)
    (sep : i+8 ≤ j) (a : Word) (h : AtByte (x+word i) 8 a) : ¬AtByte (x+word j) 8 a := by
  obtain ⟨⟨k,hk⟩,rfl⟩ := h
  rintro ⟨⟨l,hl⟩,eq⟩
  change x + word i + word k = x + word j + word l at eq
  rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.add_comm x,BitVec.add_comm x] at eq
  have eq := congrArg (· - x) eq
  simp only [BitVec.add_sub_cancel,word,← BitVec.ofNat_add] at eq
  have eq := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at eq
  omega

theorem step_start (e : Boundary c p s) (g : Cursor) : Progress c p s ⟨.start,g⟩ := by
  intro rs path ok t inv
  obtain ⟨rfl,rfl,eq⟩ := inv
  change g = c.initial at eq
  subst g
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack := by
    rw [prepare_read (by decide)]; exact e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-176#12) input
  have adjust : c.stack + (-176#12).signExtend 64 = c.frame := by
    rw [Call.frame,BitVec.sub_eq_add_neg]; rfl
  rw [adjust] at ex
  let m1 := advanceRegister c.base 0 s .x2 c.frame
  obtain ⟨first,l1⟩ := l0.writeReg (j := 1) e .x2 c.frame rfl (by decide) rfl ex
  have r0 : Recorded c (event c.base 0) s m1 := first.recorded rfl
  have ptr1 : m1.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr] <;> rfl
  have val1 : m1.regs.get? .x1 = some (c.caller) := by
    simp (disch := decide) only [m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr] <;> rfl
  let m2 := storeAdvanced p c.base 1 m1 (c.frame) (c.caller)
  have ok1 : c.writable (c.frame) := .inl ⟨0,by decide,by decide,by simp [word]⟩
  obtain ⟨h1,l2⟩ := l1.store (j:=2) (word:=c.caller) (ptr:=c.frame) (a:=c.frame) e
    (.Regidx 1) (.Regidx 2) 0 rfl ok1 (alignWrite e ok1) (BitVec.add_zero _)
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr1))
    (read_x1 _ _ ((prepare_read (by decide)).trans val1)) rfl
  have r1 : Recorded c (event c.base 1 (some (c.frame,8))) m1 m2 := by
    apply h1.recorded
    change event c.base 1 ((m1.regs.get? .x2).map (fun y => (y + (0#64),8))) = _
    rw [ptr1]; simp
  obtain ⟨v8,k8⟩ := e.savedRegisters .x8 (by decide)
  have ptr2 : m2.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,k8] <;> rfl
  have val2 : m2.regs.get? .x8 = some (v8) := by
    simp (disch := decide) only [m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,k8] <;> rfl
  let m3 := storeAdvanced p c.base 2 m2 (c.frame+8) (v8)
  have ok2 : c.writable (c.frame+8) := .inl ⟨8,by decide,by decide,rfl⟩
  obtain ⟨h2,l3⟩ := l2.store (j:=3) (word:=v8) (ptr:=c.frame) (a:=c.frame+8) e
    (.Regidx 8) (.Regidx 2) 8 rfl ok2 (alignWrite e ok2) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr2))
    (reg8 _ _ ((prepare_read (by decide)).trans val2)) rfl
  have r2 : Recorded c (event c.base 2 (some (c.frame+8,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x2).map (fun y => (y + (8#64),8))) = _
    rw [ptr2]; rfl
  obtain ⟨v9,k9⟩ := e.savedRegisters .x9 (by decide)
  have ptr3 : m3.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,k8,k9] <;> rfl
  have val3 : m3.regs.get? .x9 = some (v9) := by
    simp (disch := decide) only [m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,k8,k9] <;> rfl
  let m4 := storeAdvanced p c.base 3 m3 (c.frame+16) (v9)
  have ok3 : c.writable (c.frame+16) := .inl ⟨16,by decide,by decide,rfl⟩
  obtain ⟨h3,l4⟩ := l3.store (j:=4) (word:=v9) (ptr:=c.frame) (a:=c.frame+16) e
    (.Regidx 9) (.Regidx 2) 16 rfl ok3 (alignWrite e ok3) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr3))
    (reg9 _ _ ((prepare_read (by decide)).trans val3)) rfl
  have r3 : Recorded c (event c.base 3 (some (c.frame+16,8))) m3 m4 := by
    apply h3.recorded
    change event c.base 3 ((m3.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr3]; rfl
  obtain ⟨v18,k18⟩ := e.savedRegisters .x18 (by decide)
  have ptr4 : m4.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,k8,k9,k18] <;> rfl
  have val4 : m4.regs.get? .x18 = some (v18) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,k8,k9,k18] <;> rfl
  let m5 := storeAdvanced p c.base 4 m4 (c.frame+24) (v18)
  have ok4 : c.writable (c.frame+24) := .inl ⟨24,by decide,by decide,rfl⟩
  obtain ⟨h4,l5⟩ := l4.store (j:=5) (word:=v18) (ptr:=c.frame) (a:=c.frame+24) e
    (.Regidx 18) (.Regidx 2) 24 rfl ok4 (alignWrite e ok4) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr4))
    (reg18 _ _ ((prepare_read (by decide)).trans val4)) rfl
  have r4 : Recorded c (event c.base 4 (some (c.frame+24,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr4]; rfl
  obtain ⟨v19,k19⟩ := e.savedRegisters .x19 (by decide)
  have ptr5 : m5.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,k8,k9,k18,k19] <;> rfl
  have val5 : m5.regs.get? .x19 = some (v19) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,k8,k9,k18,k19] <;> rfl
  let m6 := storeAdvanced p c.base 5 m5 (c.frame+32) (v19)
  have ok5 : c.writable (c.frame+32) := .inl ⟨32,by decide,by decide,rfl⟩
  obtain ⟨h5,l6⟩ := l5.store (j:=6) (word:=v19) (ptr:=c.frame) (a:=c.frame+32) e
    (.Regidx 19) (.Regidx 2) 32 rfl ok5 (alignWrite e ok5) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr5))
    (reg19 _ _ ((prepare_read (by decide)).trans val5)) rfl
  have r5 : Recorded c (event c.base 5 (some (c.frame+32,8))) m5 m6 := by
    apply h5.recorded
    change event c.base 5 ((m5.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr5]; rfl
  obtain ⟨v20,k20⟩ := e.savedRegisters .x20 (by decide)
  have ptr6 : m6.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,k8,k9,k18,k19,k20] <;> rfl
  have val6 : m6.regs.get? .x20 = some (v20) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,k8,k9,k18,k19,k20] <;> rfl
  let m7 := storeAdvanced p c.base 6 m6 (c.frame+40) (v20)
  have ok6 : c.writable (c.frame+40) := .inl ⟨40,by decide,by decide,rfl⟩
  obtain ⟨h6,l7⟩ := l6.store (j:=7) (word:=v20) (ptr:=c.frame) (a:=c.frame+40) e
    (.Regidx 20) (.Regidx 2) 40 rfl ok6 (alignWrite e ok6) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr6))
    (reg20 _ _ ((prepare_read (by decide)).trans val6)) rfl
  have r6 : Recorded c (event c.base 6 (some (c.frame+40,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [ptr6]; rfl
  obtain ⟨v21,k21⟩ := e.savedRegisters .x21 (by decide)
  have ptr7 : m7.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,k8,k9,k18,k19,k20,k21] <;> rfl
  have val7 : m7.regs.get? .x21 = some (v21) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,k8,k9,k18,k19,k20,k21] <;> rfl
  let m8 := storeAdvanced p c.base 7 m7 (c.frame+48) (v21)
  have ok7 : c.writable (c.frame+48) := .inl ⟨48,by decide,by decide,rfl⟩
  obtain ⟨h7,l8⟩ := l7.store (j:=8) (word:=v21) (ptr:=c.frame) (a:=c.frame+48) e
    (.Regidx 21) (.Regidx 2) 48 rfl ok7 (alignWrite e ok7) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr7))
    (reg21 _ _ ((prepare_read (by decide)).trans val7)) rfl
  have r7 : Recorded c (event c.base 7 (some (c.frame+48,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr7]; rfl
  obtain ⟨v22,k22⟩ := e.savedRegisters .x22 (by decide)
  have ptr8 : m8.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,k8,k9,k18,k19,k20,k21,k22] <;> rfl
  have val8 : m8.regs.get? .x22 = some (v22) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,k8,k9,k18,k19,k20,k21,k22] <;> rfl
  let m9 := storeAdvanced p c.base 8 m8 (c.frame+56) (v22)
  have ok8 : c.writable (c.frame+56) := .inl ⟨56,by decide,by decide,rfl⟩
  obtain ⟨h8,l9⟩ := l8.store (j:=9) (word:=v22) (ptr:=c.frame) (a:=c.frame+56) e
    (.Regidx 22) (.Regidx 2) 56 rfl ok8 (alignWrite e ok8) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr8))
    (reg22 _ _ ((prepare_read (by decide)).trans val8)) rfl
  have r8 : Recorded c (event c.base 8 (some (c.frame+56,8))) m8 m9 := by
    apply h8.recorded
    change event c.base 8 ((m8.regs.get? .x2).map (fun y => (y + (56#64),8))) = _
    rw [ptr8]; rfl
  obtain ⟨v23,k23⟩ := e.savedRegisters .x23 (by decide)
  have ptr9 : m9.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,k8,k9,k18,k19,k20,k21,k22,k23] <;> rfl
  have val9 : m9.regs.get? .x23 = some (v23) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,k8,k9,k18,k19,k20,k21,k22,k23] <;> rfl
  let m10 := storeAdvanced p c.base 9 m9 (c.frame+64) (v23)
  have ok9 : c.writable (c.frame+64) := .inl ⟨64,by decide,by decide,rfl⟩
  obtain ⟨h9,l10⟩ := l9.store (j:=10) (word:=v23) (ptr:=c.frame) (a:=c.frame+64) e
    (.Regidx 23) (.Regidx 2) 64 rfl ok9 (alignWrite e ok9) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr9))
    (reg23 _ _ ((prepare_read (by decide)).trans val9)) rfl
  have r9 : Recorded c (event c.base 9 (some (c.frame+64,8))) m9 m10 := by
    apply h9.recorded
    change event c.base 9 ((m9.regs.get? .x2).map (fun y => (y + (64#64),8))) = _
    rw [ptr9]; rfl
  obtain ⟨v24,k24⟩ := e.savedRegisters .x24 (by decide)
  have ptr10 : m10.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24] <;> rfl
  have val10 : m10.regs.get? .x24 = some (v24) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24] <;> rfl
  let m11 := storeAdvanced p c.base 10 m10 (c.frame+72) (v24)
  have ok10 : c.writable (c.frame+72) := .inl ⟨72,by decide,by decide,rfl⟩
  obtain ⟨h10,l11⟩ := l10.store (j:=11) (word:=v24) (ptr:=c.frame) (a:=c.frame+72) e
    (.Regidx 24) (.Regidx 2) 72 rfl ok10 (alignWrite e ok10) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr10))
    (reg24 _ _ ((prepare_read (by decide)).trans val10)) rfl
  have r10 : Recorded c (event c.base 10 (some (c.frame+72,8))) m10 m11 := by
    apply h10.recorded
    change event c.base 10 ((m10.regs.get? .x2).map (fun y => (y + (72#64),8))) = _
    rw [ptr10]; rfl
  obtain ⟨v25,k25⟩ := e.savedRegisters .x25 (by decide)
  have ptr11 : m11.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25] <;> rfl
  have val11 : m11.regs.get? .x25 = some (v25) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25] <;> rfl
  let m12 := storeAdvanced p c.base 11 m11 (c.frame+80) (v25)
  have ok11 : c.writable (c.frame+80) := .inl ⟨80,by decide,by decide,rfl⟩
  obtain ⟨h11,l12⟩ := l11.store (j:=12) (word:=v25) (ptr:=c.frame) (a:=c.frame+80) e
    (.Regidx 25) (.Regidx 2) 80 rfl ok11 (alignWrite e ok11) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr11))
    (reg25 _ _ ((prepare_read (by decide)).trans val11)) rfl
  have r11 : Recorded c (event c.base 11 (some (c.frame+80,8))) m11 m12 := by
    apply h11.recorded
    change event c.base 11 ((m11.regs.get? .x2).map (fun y => (y + (80#64),8))) = _
    rw [ptr11]; rfl
  obtain ⟨v26,k26⟩ := e.savedRegisters .x26 (by decide)
  have ptr12 : m12.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26] <;> rfl
  have val12 : m12.regs.get? .x26 = some (v26) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26] <;> rfl
  let m13 := storeAdvanced p c.base 12 m12 (c.frame+88) (v26)
  have ok12 : c.writable (c.frame+88) := .inl ⟨88,by decide,by decide,rfl⟩
  obtain ⟨h12,l13⟩ := l12.store (j:=13) (word:=v26) (ptr:=c.frame) (a:=c.frame+88) e
    (.Regidx 26) (.Regidx 2) 88 rfl ok12 (alignWrite e ok12) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr12))
    (reg26 _ _ ((prepare_read (by decide)).trans val12)) rfl
  have r12 : Recorded c (event c.base 12 (some (c.frame+88,8))) m12 m13 := by
    apply h12.recorded
    change event c.base 12 ((m12.regs.get? .x2).map (fun y => (y + (88#64),8))) = _
    rw [ptr12]; rfl
  obtain ⟨v27,k27⟩ := e.savedRegisters .x27 (by decide)
  have ptr13 : m13.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27] <;> rfl
  have val13 : m13.regs.get? .x27 = some (v27) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27] <;> rfl
  let m14 := storeAdvanced p c.base 13 m13 (c.frame+96) (v27)
  have ok13 : c.writable (c.frame+96) := .inl ⟨96,by decide,by decide,rfl⟩
  obtain ⟨h13,l14⟩ := l13.store (j:=14) (word:=v27) (ptr:=c.frame) (a:=c.frame+96) e
    (.Regidx 27) (.Regidx 2) 96 rfl ok13 (alignWrite e ok13) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr13))
    (reg27 _ _ ((prepare_read (by decide)).trans val13)) rfl
  have r13 : Recorded c (event c.base 13 (some (c.frame+96,8))) m13 m14 := by
    apply h13.recorded
    change event c.base 13 ((m13.regs.get? .x2).map (fun y => (y + (96#64),8))) = _
    rw [ptr13]; rfl

  have d1 : Delta p c.localMem.Contains s m1 := (Delta.refl _ _ s).same rfl
  have own1 := stackWord (a:=c.frame) e (show c.localWord (c.frame) from ⟨0,by decide,by decide,by simp [word]⟩)
  have d2 : Delta p c.localMem.Contains s m2 :=
    (Delta.word e d1 ok1 own1 c.caller).same rfl
  have same1 : loadWord p m2 = loadWord p (storeWord p m1 (c.frame) c.caller) :=
    sameRead _ rfl
  have own2 := stackWord (a:=c.frame+8) e (show c.localWord (c.frame+8) from ⟨8,by decide,by decide,rfl⟩)
  have d3 : Delta p c.localMem.Contains s m3 :=
    (Delta.word e d2 ok2 own2 v8).same rfl
  have same2 : loadWord p m3 = loadWord p (storeWord p m2 (c.frame+8) v8) :=
    sameRead _ rfl
  have own3 := stackWord (a:=c.frame+16) e (show c.localWord (c.frame+16) from ⟨16,by decide,by decide,rfl⟩)
  have d4 : Delta p c.localMem.Contains s m4 :=
    (Delta.word e d3 ok3 own3 v9).same rfl
  have same3 : loadWord p m4 = loadWord p (storeWord p m3 (c.frame+16) v9) :=
    sameRead _ rfl
  have own4 := stackWord (a:=c.frame+24) e (show c.localWord (c.frame+24) from ⟨24,by decide,by decide,rfl⟩)
  have d5 : Delta p c.localMem.Contains s m5 :=
    (Delta.word e d4 ok4 own4 v18).same rfl
  have same4 : loadWord p m5 = loadWord p (storeWord p m4 (c.frame+24) v18) :=
    sameRead _ rfl
  have own5 := stackWord (a:=c.frame+32) e (show c.localWord (c.frame+32) from ⟨32,by decide,by decide,rfl⟩)
  have d6 : Delta p c.localMem.Contains s m6 :=
    (Delta.word e d5 ok5 own5 v19).same rfl
  have same5 : loadWord p m6 = loadWord p (storeWord p m5 (c.frame+32) v19) :=
    sameRead _ rfl
  have own6 := stackWord (a:=c.frame+40) e (show c.localWord (c.frame+40) from ⟨40,by decide,by decide,rfl⟩)
  have d7 : Delta p c.localMem.Contains s m7 :=
    (Delta.word e d6 ok6 own6 v20).same rfl
  have same6 : loadWord p m7 = loadWord p (storeWord p m6 (c.frame+40) v20) :=
    sameRead _ rfl
  have own7 := stackWord (a:=c.frame+48) e (show c.localWord (c.frame+48) from ⟨48,by decide,by decide,rfl⟩)
  have d8 : Delta p c.localMem.Contains s m8 :=
    (Delta.word e d7 ok7 own7 v21).same rfl
  have same7 : loadWord p m8 = loadWord p (storeWord p m7 (c.frame+48) v21) :=
    sameRead _ rfl
  have own8 := stackWord (a:=c.frame+56) e (show c.localWord (c.frame+56) from ⟨56,by decide,by decide,rfl⟩)
  have d9 : Delta p c.localMem.Contains s m9 :=
    (Delta.word e d8 ok8 own8 v22).same rfl
  have same8 : loadWord p m9 = loadWord p (storeWord p m8 (c.frame+56) v22) :=
    sameRead _ rfl
  have own9 := stackWord (a:=c.frame+64) e (show c.localWord (c.frame+64) from ⟨64,by decide,by decide,rfl⟩)
  have d10 : Delta p c.localMem.Contains s m10 :=
    (Delta.word e d9 ok9 own9 v23).same rfl
  have same9 : loadWord p m10 = loadWord p (storeWord p m9 (c.frame+64) v23) :=
    sameRead _ rfl
  have own10 := stackWord (a:=c.frame+72) e (show c.localWord (c.frame+72) from ⟨72,by decide,by decide,rfl⟩)
  have d11 : Delta p c.localMem.Contains s m11 :=
    (Delta.word e d10 ok10 own10 v24).same rfl
  have same10 : loadWord p m11 = loadWord p (storeWord p m10 (c.frame+72) v24) :=
    sameRead _ rfl
  have own11 := stackWord (a:=c.frame+80) e (show c.localWord (c.frame+80) from ⟨80,by decide,by decide,rfl⟩)
  have d12 : Delta p c.localMem.Contains s m12 :=
    (Delta.word e d11 ok11 own11 v25).same rfl
  have same11 : loadWord p m12 = loadWord p (storeWord p m11 (c.frame+80) v25) :=
    sameRead _ rfl
  have own12 := stackWord (a:=c.frame+88) e (show c.localWord (c.frame+88) from ⟨88,by decide,by decide,rfl⟩)
  have d13 : Delta p c.localMem.Contains s m13 :=
    (Delta.word e d12 ok12 own12 v26).same rfl
  have same12 : loadWord p m13 = loadWord p (storeWord p m12 (c.frame+88) v26) :=
    sameRead _ rfl
  have own13 := stackWord (a:=c.frame+96) e (show c.localWord (c.frame+96) from ⟨96,by decide,by decide,rfl⟩)
  have d14 : Delta p c.localMem.Contains s m14 :=
    (Delta.word e d13 ok13 own13 v27).same rfl
  have same13 : loadWord p m14 = loadWord p (storeWord p m13 (c.frame+96) v27) :=
    sameRead _ rfl

  have backup : Backup c p s m14 := by
    constructor
    · have here : ∀ x, AtByte (c.frame) 8 x → c.owned x := by
        rintro x ⟨⟨j,hj⟩,rfl⟩; exact .inl (own1 j hj)
      rw [same13,preserved e ok13 here (by simpa [word] using stackDifferent c.frame 0 96 (by decide) (by decide) (by decide))]
      rw [same12,preserved e ok12 here (by simpa [word] using stackDifferent c.frame 0 88 (by decide) (by decide) (by decide))]
      rw [same11,preserved e ok11 here (by simpa [word] using stackDifferent c.frame 0 80 (by decide) (by decide) (by decide))]
      rw [same10,preserved e ok10 here (by simpa [word] using stackDifferent c.frame 0 72 (by decide) (by decide) (by decide))]
      rw [same9,preserved e ok9 here (by simpa [word] using stackDifferent c.frame 0 64 (by decide) (by decide) (by decide))]
      rw [same8,preserved e ok8 here (by simpa [word] using stackDifferent c.frame 0 56 (by decide) (by decide) (by decide))]
      rw [same7,preserved e ok7 here (by simpa [word] using stackDifferent c.frame 0 48 (by decide) (by decide) (by decide))]
      rw [same6,preserved e ok6 here (by simpa [word] using stackDifferent c.frame 0 40 (by decide) (by decide) (by decide))]
      rw [same5,preserved e ok5 here (by simpa [word] using stackDifferent c.frame 0 32 (by decide) (by decide) (by decide))]
      rw [same4,preserved e ok4 here (by simpa [word] using stackDifferent c.frame 0 24 (by decide) (by decide) (by decide))]
      rw [same3,preserved e ok3 here (by simpa [word] using stackDifferent c.frame 0 16 (by decide) (by decide) (by decide))]
      rw [same2,preserved e ok2 here (by simpa [word] using stackDifferent c.frame 0 8 (by decide) (by decide) (by decide))]
      rw [same1,latest e _ ok1]
      exact e.returnPtr
    · have here : ∀ x, AtByte (c.frame+8) 8 x → c.owned x := by
        rintro x ⟨⟨j,hj⟩,rfl⟩; exact .inl (own2 j hj)
      rw [same13,preserved e ok13 here (by simpa [word] using stackDifferent c.frame 8 96 (by decide) (by decide) (by decide))]
      rw [same12,preserved e ok12 here (by simpa [word] using stackDifferent c.frame 8 88 (by decide) (by decide) (by decide))]
      rw [same11,preserved e ok11 here (by simpa [word] using stackDifferent c.frame 8 80 (by decide) (by decide) (by decide))]
      rw [same10,preserved e ok10 here (by simpa [word] using stackDifferent c.frame 8 72 (by decide) (by decide) (by decide))]
      rw [same9,preserved e ok9 here (by simpa [word] using stackDifferent c.frame 8 64 (by decide) (by decide) (by decide))]
      rw [same8,preserved e ok8 here (by simpa [word] using stackDifferent c.frame 8 56 (by decide) (by decide) (by decide))]
      rw [same7,preserved e ok7 here (by simpa [word] using stackDifferent c.frame 8 48 (by decide) (by decide) (by decide))]
      rw [same6,preserved e ok6 here (by simpa [word] using stackDifferent c.frame 8 40 (by decide) (by decide) (by decide))]
      rw [same5,preserved e ok5 here (by simpa [word] using stackDifferent c.frame 8 32 (by decide) (by decide) (by decide))]
      rw [same4,preserved e ok4 here (by simpa [word] using stackDifferent c.frame 8 24 (by decide) (by decide) (by decide))]
      rw [same3,preserved e ok3 here (by simpa [word] using stackDifferent c.frame 8 16 (by decide) (by decide) (by decide))]
      rw [same2,latest e _ ok2]
      exact k8
    · have here : ∀ x, AtByte (c.frame+16) 8 x → c.owned x := by
        rintro x ⟨⟨j,hj⟩,rfl⟩; exact .inl (own3 j hj)
      rw [same13,preserved e ok13 here (by simpa [word] using stackDifferent c.frame 16 96 (by decide) (by decide) (by decide))]
      rw [same12,preserved e ok12 here (by simpa [word] using stackDifferent c.frame 16 88 (by decide) (by decide) (by decide))]
      rw [same11,preserved e ok11 here (by simpa [word] using stackDifferent c.frame 16 80 (by decide) (by decide) (by decide))]
      rw [same10,preserved e ok10 here (by simpa [word] using stackDifferent c.frame 16 72 (by decide) (by decide) (by decide))]
      rw [same9,preserved e ok9 here (by simpa [word] using stackDifferent c.frame 16 64 (by decide) (by decide) (by decide))]
      rw [same8,preserved e ok8 here (by simpa [word] using stackDifferent c.frame 16 56 (by decide) (by decide) (by decide))]
      rw [same7,preserved e ok7 here (by simpa [word] using stackDifferent c.frame 16 48 (by decide) (by decide) (by decide))]
      rw [same6,preserved e ok6 here (by simpa [word] using stackDifferent c.frame 16 40 (by decide) (by decide) (by decide))]
      rw [same5,preserved e ok5 here (by simpa [word] using stackDifferent c.frame 16 32 (by decide) (by decide) (by decide))]
      rw [same4,preserved e ok4 here (by simpa [word] using stackDifferent c.frame 16 24 (by decide) (by decide) (by decide))]
      rw [same3,latest e _ ok3]
      exact k9
    · have here : ∀ x, AtByte (c.frame+24) 8 x → c.owned x := by
        rintro x ⟨⟨j,hj⟩,rfl⟩; exact .inl (own4 j hj)
      rw [same13,preserved e ok13 here (by simpa [word] using stackDifferent c.frame 24 96 (by decide) (by decide) (by decide))]
      rw [same12,preserved e ok12 here (by simpa [word] using stackDifferent c.frame 24 88 (by decide) (by decide) (by decide))]
      rw [same11,preserved e ok11 here (by simpa [word] using stackDifferent c.frame 24 80 (by decide) (by decide) (by decide))]
      rw [same10,preserved e ok10 here (by simpa [word] using stackDifferent c.frame 24 72 (by decide) (by decide) (by decide))]
      rw [same9,preserved e ok9 here (by simpa [word] using stackDifferent c.frame 24 64 (by decide) (by decide) (by decide))]
      rw [same8,preserved e ok8 here (by simpa [word] using stackDifferent c.frame 24 56 (by decide) (by decide) (by decide))]
      rw [same7,preserved e ok7 here (by simpa [word] using stackDifferent c.frame 24 48 (by decide) (by decide) (by decide))]
      rw [same6,preserved e ok6 here (by simpa [word] using stackDifferent c.frame 24 40 (by decide) (by decide) (by decide))]
      rw [same5,preserved e ok5 here (by simpa [word] using stackDifferent c.frame 24 32 (by decide) (by decide) (by decide))]
      rw [same4,latest e _ ok4]
      exact k18
    · have here : ∀ x, AtByte (c.frame+32) 8 x → c.owned x := by
        rintro x ⟨⟨j,hj⟩,rfl⟩; exact .inl (own5 j hj)
      rw [same13,preserved e ok13 here (by simpa [word] using stackDifferent c.frame 32 96 (by decide) (by decide) (by decide))]
      rw [same12,preserved e ok12 here (by simpa [word] using stackDifferent c.frame 32 88 (by decide) (by decide) (by decide))]
      rw [same11,preserved e ok11 here (by simpa [word] using stackDifferent c.frame 32 80 (by decide) (by decide) (by decide))]
      rw [same10,preserved e ok10 here (by simpa [word] using stackDifferent c.frame 32 72 (by decide) (by decide) (by decide))]
      rw [same9,preserved e ok9 here (by simpa [word] using stackDifferent c.frame 32 64 (by decide) (by decide) (by decide))]
      rw [same8,preserved e ok8 here (by simpa [word] using stackDifferent c.frame 32 56 (by decide) (by decide) (by decide))]
      rw [same7,preserved e ok7 here (by simpa [word] using stackDifferent c.frame 32 48 (by decide) (by decide) (by decide))]
      rw [same6,preserved e ok6 here (by simpa [word] using stackDifferent c.frame 32 40 (by decide) (by decide) (by decide))]
      rw [same5,latest e _ ok5]
      exact k19
    · have here : ∀ x, AtByte (c.frame+40) 8 x → c.owned x := by
        rintro x ⟨⟨j,hj⟩,rfl⟩; exact .inl (own6 j hj)
      rw [same13,preserved e ok13 here (by simpa [word] using stackDifferent c.frame 40 96 (by decide) (by decide) (by decide))]
      rw [same12,preserved e ok12 here (by simpa [word] using stackDifferent c.frame 40 88 (by decide) (by decide) (by decide))]
      rw [same11,preserved e ok11 here (by simpa [word] using stackDifferent c.frame 40 80 (by decide) (by decide) (by decide))]
      rw [same10,preserved e ok10 here (by simpa [word] using stackDifferent c.frame 40 72 (by decide) (by decide) (by decide))]
      rw [same9,preserved e ok9 here (by simpa [word] using stackDifferent c.frame 40 64 (by decide) (by decide) (by decide))]
      rw [same8,preserved e ok8 here (by simpa [word] using stackDifferent c.frame 40 56 (by decide) (by decide) (by decide))]
      rw [same7,preserved e ok7 here (by simpa [word] using stackDifferent c.frame 40 48 (by decide) (by decide) (by decide))]
      rw [same6,latest e _ ok6]
      exact k20
    · have here : ∀ x, AtByte (c.frame+48) 8 x → c.owned x := by
        rintro x ⟨⟨j,hj⟩,rfl⟩; exact .inl (own7 j hj)
      rw [same13,preserved e ok13 here (by simpa [word] using stackDifferent c.frame 48 96 (by decide) (by decide) (by decide))]
      rw [same12,preserved e ok12 here (by simpa [word] using stackDifferent c.frame 48 88 (by decide) (by decide) (by decide))]
      rw [same11,preserved e ok11 here (by simpa [word] using stackDifferent c.frame 48 80 (by decide) (by decide) (by decide))]
      rw [same10,preserved e ok10 here (by simpa [word] using stackDifferent c.frame 48 72 (by decide) (by decide) (by decide))]
      rw [same9,preserved e ok9 here (by simpa [word] using stackDifferent c.frame 48 64 (by decide) (by decide) (by decide))]
      rw [same8,preserved e ok8 here (by simpa [word] using stackDifferent c.frame 48 56 (by decide) (by decide) (by decide))]
      rw [same7,latest e _ ok7]
      exact k21
    · have here : ∀ x, AtByte (c.frame+56) 8 x → c.owned x := by
        rintro x ⟨⟨j,hj⟩,rfl⟩; exact .inl (own8 j hj)
      rw [same13,preserved e ok13 here (by simpa [word] using stackDifferent c.frame 56 96 (by decide) (by decide) (by decide))]
      rw [same12,preserved e ok12 here (by simpa [word] using stackDifferent c.frame 56 88 (by decide) (by decide) (by decide))]
      rw [same11,preserved e ok11 here (by simpa [word] using stackDifferent c.frame 56 80 (by decide) (by decide) (by decide))]
      rw [same10,preserved e ok10 here (by simpa [word] using stackDifferent c.frame 56 72 (by decide) (by decide) (by decide))]
      rw [same9,preserved e ok9 here (by simpa [word] using stackDifferent c.frame 56 64 (by decide) (by decide) (by decide))]
      rw [same8,latest e _ ok8]
      exact k22
    · have here : ∀ x, AtByte (c.frame+64) 8 x → c.owned x := by
        rintro x ⟨⟨j,hj⟩,rfl⟩; exact .inl (own9 j hj)
      rw [same13,preserved e ok13 here (by simpa [word] using stackDifferent c.frame 64 96 (by decide) (by decide) (by decide))]
      rw [same12,preserved e ok12 here (by simpa [word] using stackDifferent c.frame 64 88 (by decide) (by decide) (by decide))]
      rw [same11,preserved e ok11 here (by simpa [word] using stackDifferent c.frame 64 80 (by decide) (by decide) (by decide))]
      rw [same10,preserved e ok10 here (by simpa [word] using stackDifferent c.frame 64 72 (by decide) (by decide) (by decide))]
      rw [same9,latest e _ ok9]
      exact k23
    · have here : ∀ x, AtByte (c.frame+72) 8 x → c.owned x := by
        rintro x ⟨⟨j,hj⟩,rfl⟩; exact .inl (own10 j hj)
      rw [same13,preserved e ok13 here (by simpa [word] using stackDifferent c.frame 72 96 (by decide) (by decide) (by decide))]
      rw [same12,preserved e ok12 here (by simpa [word] using stackDifferent c.frame 72 88 (by decide) (by decide) (by decide))]
      rw [same11,preserved e ok11 here (by simpa [word] using stackDifferent c.frame 72 80 (by decide) (by decide) (by decide))]
      rw [same10,latest e _ ok10]
      exact k24
    · have here : ∀ x, AtByte (c.frame+80) 8 x → c.owned x := by
        rintro x ⟨⟨j,hj⟩,rfl⟩; exact .inl (own11 j hj)
      rw [same13,preserved e ok13 here (by simpa [word] using stackDifferent c.frame 80 96 (by decide) (by decide) (by decide))]
      rw [same12,preserved e ok12 here (by simpa [word] using stackDifferent c.frame 80 88 (by decide) (by decide) (by decide))]
      rw [same11,latest e _ ok11]
      exact k25
    · have here : ∀ x, AtByte (c.frame+88) 8 x → c.owned x := by
        rintro x ⟨⟨j,hj⟩,rfl⟩; exact .inl (own12 j hj)
      rw [same13,preserved e ok13 here (by simpa [word] using stackDifferent c.frame 88 96 (by decide) (by decide) (by decide))]
      rw [same12,latest e _ ok12]
      exact k26
    · have here : ∀ x, AtByte (c.frame+96) 8 x → c.owned x := by
        rintro x ⟨⟨j,hj⟩,rfl⟩; exact .inl (own13 j hj)
      rw [same13,latest e _ ok13]
      exact k27

  have request (k : Nat) (hi : k+8 ≤ 32) :
      loadWord p m14 (c.request+word k) = loadWord p s (c.request+word k) := by
    apply mapped_equal
    intro j hj
    apply Delta.outside e d14 (fun _ h => .inl h)
    apply Or.inr
    apply Or.inl
    unfold word
    rw [address_offset]
    exact region_contains_offset _ e.requestValid _ (show k+j < 32 by omega)
  have init0 := request 0 (by decide)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at init0
  have initState (i : Nat) (hi : Fits c.q i) :=
    Delta.read e d14 (fun _ h => .inl h) (a:=c.state+word i)
      (fun _ h => .inr (.inl (statePart e hi h))) (fun _ h => e.disjoint _ (statePart e hi h))
  have placed := e.view.original
  have fl := initState _ (streamField (e.valid _ _ .start) 24 (by decide) (by decide))
  have wi := initState _ (streamField (e.valid _ _ .start) 16 (by decide) (by decide))
  simp only [word,BitVec.ofNat_add,← BitVec.add_assoc] at fl wi
  have src14 : m14.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,e.receiptPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27] <;> rfl
  have ex14 := Observed.RISCV64.execute_addi (prepared c.base 14 m14) _ (.Regidx 10) (.Regidx 25) 0 _
    (reg10 _ _ ((prepare_read (by decide)).trans src14)) (put25 _ _)
  let m15 := advanceRegister c.base 14 m14 .x25 (c.state + 0#64)
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x25 (c.state + 0#64) rfl (by decide) rfl ex14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  have src15 : m15.regs.get? .x13 = some (c.receipt) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,e.receiptPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27] <;> rfl
  have ex15 := Observed.RISCV64.execute_addi (prepared c.base 15 m15) _ (.Regidx 13) (.Regidx 26) 0 _
    (reg13 _ _ ((prepare_read (by decide)).trans src15)) (put26 _ _)
  let m16 := advanceRegister c.base 15 m15 .x26 (c.receipt + 0#64)
  obtain ⟨h15,l16⟩ := l15.writeReg (j:=16) e .x26 (c.receipt + 0#64) rfl (by decide) rfl ex15
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  have ptr16 : m16.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,e.receiptPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27] <;> rfl
  have ok16 : c.readable (c.request) 8 := .inl ⟨rfl,.inr (.inl rfl)⟩
  have read16 : loadWord p m16 (c.request) = word c.q.conn := by
    exact init0.trans placed.conn
  let m17 := advanceRegister c.base 16 m16 .x9 (word c.q.conn)
  obtain ⟨h16,l17⟩ := l16.load (j:=17) (ptr:=c.request) (a:=c.request) (word:=word c.q.conn) e
    (.Regidx 11) (.Regidx 9) 0 .x9 id rfl ok16 (alignRead e ok16) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans ptr16))
    read16 put9 rfl (by decide) rfl
  have r16 : Recorded c (event c.base 16 (some (c.request,8))) m16 m17 := by
    apply h16.recorded
    change event c.base 16 ((m16.regs.get? .x11).map (fun y => (y + (0#64),8))) = _
    rw [ptr16]; simp
  have ptr17 : m17.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,e.receiptPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27] <;> rfl
  have ok17 : c.readable (c.request+8) 8 := .inl ⟨rfl,.inr (.inr (.inl rfl))⟩
  have read17 : loadWord p m17 (c.request+8) = word c.q.slot := by
    exact (request 8 (by decide)).trans placed.slot
  let m18 := advanceRegister c.base 17 m17 .x18 (word c.q.slot)
  obtain ⟨h17,l18⟩ := l17.load (j:=18) (ptr:=c.request) (a:=c.request+8) (word:=word c.q.slot) e
    (.Regidx 11) (.Regidx 18) 8 .x18 id rfl ok17 (alignRead e ok17) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr17))
    read17 put18 rfl (by decide) rfl
  have r17 : Recorded c (event c.base 17 (some (c.request+8,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x11).map (fun y => (y + (8#64),8))) = _
    rw [ptr17]; rfl
  have ptr18 : m18.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,e.receiptPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27] <;> rfl
  have ok18 : c.readable (c.request+16) 8 := .inl ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩
  have read18 : loadWord p m18 (c.request+16) = c.q.skip := by
    exact (request 16 (by decide)).trans placed.skip
  let m19 := advanceRegister c.base 18 m18 .x24 (c.q.skip)
  obtain ⟨h18,l19⟩ := l18.load (j:=19) (ptr:=c.request) (a:=c.request+16) (word:=c.q.skip) e
    (.Regidx 11) (.Regidx 24) 16 .x24 id rfl ok18 (alignRead e ok18) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr18))
    read18 put24 rfl (by decide) rfl
  have r18 : Recorded c (event c.base 18 (some (c.request+16,8))) m18 m19 := by
    apply h18.recorded
    change event c.base 18 ((m18.regs.get? .x11).map (fun y => (y + (16#64),8))) = _
    rw [ptr18]; rfl
  have ptr19 : m19.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,e.receiptPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27] <;> rfl
  have ok19 : c.readable (c.request+24) 8 := .inl ⟨rfl,.inr (.inr (.inr (.inr rfl)))⟩
  have read19 : loadWord p m19 (c.request+24) = c.q.capacity := by
    exact (request 24 (by decide)).trans placed.capacity
  let m20 := advanceRegister c.base 19 m19 .x20 (c.q.capacity)
  obtain ⟨h19,l20⟩ := l19.load (j:=20) (ptr:=c.request) (a:=c.request+24) (word:=c.q.capacity) e
    (.Regidx 11) (.Regidx 20) 24 .x20 id rfl ok19 (alignRead e ok19) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr19))
    read19 put20 rfl (by decide) rfl
  have r19 : Recorded c (event c.base 19 (some (c.request+24,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x11).map (fun y => (y + (24#64),8))) = _
    rw [ptr19]; rfl
  have lhs20 : m20.regs.get? .x25 = some ((c.state + 0#64)) := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,e.receiptPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27] <;> rfl
  have rhs20 : m20.regs.get? .x9 = some (word c.q.conn) := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,e.receiptPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27] <;> rfl
  have ex20 := Observed.RISCV64.execute_add (prepared c.base 20 m20) _ (.Regidx 9) (.Regidx 25) (.Regidx 9) _ _
    (reg25 _ _ ((prepare_read (by decide)).trans lhs20)) (reg9 _ _ ((prepare_read (by decide)).trans rhs20)) (put9 _ _)
  let m21 := advanceRegister c.base 20 m20 .x9 ((c.state + 0#64) + word c.q.conn)
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x9 ((c.state + 0#64) + word c.q.conn) rfl (by decide) rfl ex20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  have lhs21 : m21.regs.get? .x25 = some ((c.state + 0#64)) := by
    simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,e.receiptPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27] <;> rfl
  have rhs21 : m21.regs.get? .x18 = some (word c.q.slot) := by
    simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,e.receiptPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27] <;> rfl
  have ex21 := Observed.RISCV64.execute_add (prepared c.base 21 m21) _ (.Regidx 18) (.Regidx 25) (.Regidx 18) _ _
    (reg25 _ _ ((prepare_read (by decide)).trans lhs21)) (reg18 _ _ ((prepare_read (by decide)).trans rhs21)) (put18 _ _)
  let m22 := advanceRegister c.base 21 m21 .x18 ((c.state + 0#64) + word c.q.slot)
  obtain ⟨h21,l22⟩ := l21.writeReg (j:=22) e .x18 ((c.state + 0#64) + word c.q.slot) rfl (by decide) rfl ex21
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  have lhs22 : m22.regs.get? .x12 = some (c.actions) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,e.receiptPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27] <;> rfl
  have rhs22 : m22.regs.get? .x24 = some (c.q.skip) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,e.receiptPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27] <;> rfl
  have ex22 := Observed.RISCV64.execute_add (prepared c.base 22 m22) _ (.Regidx 24) (.Regidx 12) (.Regidx 19) _ _
    (reg12 _ _ ((prepare_read (by decide)).trans lhs22)) (reg24 _ _ ((prepare_read (by decide)).trans rhs22)) (put19 _ _)
  let m23 := advanceRegister c.base 22 m22 .x19 (c.actions + c.q.skip)
  obtain ⟨h22,l23⟩ := l22.writeReg (j:=23) e .x19 (c.actions + c.q.skip) rfl (by decide) rfl ex22
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl
  have src23 : m23.regs.get? .x19 = some ((c.actions + c.q.skip)) := by
    simp (disch := decide) only [m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,e.receiptPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27] <;> rfl
  have ex23 := Observed.RISCV64.execute_addi (prepared c.base 23 m23) _ (.Regidx 19) (.Regidx 24) 0 _
    (reg19 _ _ ((prepare_read (by decide)).trans src23)) (put24 _ _)
  let m24 := advanceRegister c.base 23 m23 .x24 ((c.actions + c.q.skip) + 0#64)
  obtain ⟨h23,l24⟩ := l23.writeReg (j:=24) e .x24 ((c.actions + c.q.skip) + 0#64) rfl (by decide) rfl ex23
  have r23 : Recorded c (event c.base 23) m23 m24 := h23.recorded rfl
  have lhs24 : m24.regs.get? .x19 = some ((c.actions + c.q.skip)) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,e.receiptPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27] <;> rfl
  have rhs24 : m24.regs.get? .x20 = some (c.q.capacity) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,e.receiptPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27] <;> rfl
  have ex24 := Observed.RISCV64.execute_add (prepared c.base 24 m24) _ (.Regidx 20) (.Regidx 19) (.Regidx 20) _ _
    (reg19 _ _ ((prepare_read (by decide)).trans lhs24)) (reg20 _ _ ((prepare_read (by decide)).trans rhs24)) (put20 _ _)
  let m25 := advanceRegister c.base 24 m24 .x20 ((c.actions + c.q.skip) + c.q.capacity)
  obtain ⟨h24,l25⟩ := l24.writeReg (j:=25) e .x20 ((c.actions + c.q.skip) + c.q.capacity) rfl (by decide) rfl ex24
  have r24 : Recorded c (event c.base 24) m24 m25 := h24.recorded rfl
  have ptr25 : m25.regs.get? .x18 = some (c.state+word c.q.slot) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,e.receiptPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27] <;> rfl
  have ok25 : c.readable (c.state+word c.q.slot+24) 8 := .inl ⟨rfl,.inl (.inr (.inr ⟨_,streamField (e.valid _ _ .start) 24 (by decide) (by decide),by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩))⟩
  have read25 : loadWord p m25 (c.state+word c.q.slot+24) = c.initial.flags := by
    exact fl.trans placed.flags
  let m26 := advanceRegister c.base 25 m25 .x21 (c.initial.flags)
  obtain ⟨h25,l26⟩ := l25.load (j:=26) (ptr:=c.state+word c.q.slot) (a:=c.state+word c.q.slot+24) (word:=c.initial.flags) e
    (.Regidx 18) (.Regidx 21) 24 .x21 id rfl ok25 (alignRead e ok25) rfl
    (reg18 _ _ ((prepare_read (by decide)).trans ptr25))
    read25 put21 rfl (by decide) rfl
  have r25 : Recorded c (event c.base 25 (some (c.state+word c.q.slot+24,8))) m25 m26 := by
    apply h25.recorded
    change event c.base 25 ((m25.regs.get? .x18).map (fun y => (y + (24#64),8))) = _
    rw [ptr25]; rfl
  have ptr26 : m26.regs.get? .x18 = some (c.state+word c.q.slot) := by
    simp (disch := decide) only [m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,e.receiptPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27] <;> rfl
  have ok26 : c.readable (c.state+word c.q.slot+16) 8 := .inl ⟨rfl,.inl (.inr (.inr ⟨_,streamField (e.valid _ _ .start) 16 (by decide) (by decide),by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩))⟩
  have read26 : loadWord p m26 (c.state+word c.q.slot+16) = c.q.id := by
    exact wi.trans placed.id
  let m27 := advanceRegister c.base 26 m26 .x22 (c.q.id)
  obtain ⟨h26,l27⟩ := l26.load (j:=27) (ptr:=c.state+word c.q.slot) (a:=c.state+word c.q.slot+16) (word:=c.q.id) e
    (.Regidx 18) (.Regidx 22) 16 .x22 id rfl ok26 (alignRead e ok26) rfl
    (reg18 _ _ ((prepare_read (by decide)).trans ptr26))
    read26 put22 rfl (by decide) rfl
  have r26 : Recorded c (event c.base 26 (some (c.state+word c.q.slot+16,8))) m26 m27 := by
    apply h26.recorded
    change event c.base 26 ((m26.regs.get? .x18).map (fun y => (y + (16#64),8))) = _
    rw [ptr26]; rfl
  have seg : Segment c.base c.caller s (traceAt c.base c.state c.frame c.request c.actions c.receipt c.q ⟨.start,c.initial⟩) m27 :=
    r0 (r1 (r2 (r3 (r4 (r5 (r6 (r7 (r8 (r9 (r10 (r11 (r12 (r13 (r14 (r15 (r16 (r17 (r18 (r19 (r20 (r21 (r22 (r23 (r24 (r25 (r26 (.done _)))))))))))))))))))))))))))
  have regs : registers c m27 (Edge.dst c.q ⟨.start,c.initial⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,e.receiptPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27,Call.buffers,Addresses.stream,Addresses.connection,Addresses.pos,Cursor.pos,e.zero,show (0 : Word) = 0#64 from rfl,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,e.receiptPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27,Call.buffers,Addresses.stream,Addresses.connection,Addresses.pos,Cursor.pos,e.zero,show (0 : Word) = 0#64 from rfl,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,e.receiptPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27,Call.buffers,Addresses.stream,Addresses.connection,Addresses.pos,Cursor.pos,e.zero,show (0 : Word) = 0#64 from rfl,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,e.receiptPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27,Call.buffers,Addresses.stream,Addresses.connection,Addresses.pos,Cursor.pos,e.zero,show (0 : Word) = 0#64 from rfl,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,e.receiptPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27,Call.buffers,Addresses.stream,Addresses.connection,Addresses.pos,Cursor.pos,e.zero,show (0 : Word) = 0#64 from rfl,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,e.receiptPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27,Call.buffers,Addresses.stream,Addresses.connection,Addresses.pos,Cursor.pos,e.zero,show (0 : Word) = 0#64 from rfl,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,e.receiptPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27,Call.buffers,Addresses.stream,Addresses.connection,Addresses.pos,Cursor.pos,e.zero,show (0 : Word) = 0#64 from rfl,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,e.receiptPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27,Call.buffers,Addresses.stream,Addresses.connection,Addresses.pos,Cursor.pos,e.zero,show (0 : Word) = 0#64 from rfl,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,e.receiptPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27,Call.buffers,Addresses.stream,Addresses.connection,Addresses.pos,Cursor.pos,e.zero,show (0 : Word) = 0#64 from rfl,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
  have fr : Frame c p s m14 := ⟨l14.stable,d14.widen (fun _ h => .inl h),backup⟩
  refine ⟨m27,⟨m27,seg,rfl⟩,fr.same l27.stable rfl,?_,l27.pc,?_,regs,True.intro⟩
  · exact (d14.widen (Q:=c.scratch) (fun _ h => .inl h)).same (u:=m27) rfl
  · simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,e.returnPtr,e.stackPtr,e.statePtr,e.requestPtr,e.actionPtr,e.receiptPtr,k8,k9,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27] <;> rfl

end Libp2p.YamuxEmit.RISCV64
