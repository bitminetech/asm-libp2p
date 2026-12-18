import Proofs.ScoreDecayRISCV64Carry
noncomputable section
namespace Libp2p.ScoreDecay.RISCV64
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
variable {v w : Store} {m n : Machine}


theorem stackDifferent (x : Address) (i j : Nat) (hi : i+8 ≤ 64) (hj : j+8 ≤ 64)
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

theorem stepStart (e : Boundary c p s) : Progress c p s .start := by
  intro _ t w initial
  obtain ⟨rfl,rfl⟩ := initial
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack := by
    rw [prepare_read (by decide)]; exact e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-64#12) input
  have adjust : c.stack + (-64#12).signExtend 64 = c.frame := by
    rw [Call.frame,BitVec.sub_eq_add_neg]; rfl
  rw [adjust] at ex
  let m1 := advanceRegister c.base 0 s .x2 c.frame
  obtain ⟨first,l1⟩ := l0.writeReg (j := 1) e .x2 c.frame rfl (by decide) rfl ex
  have r0 : Recorded c (event c.base 0) s m1 := first.recorded rfl
  have ptr1 : m1.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,e.returnPtr,e.statePtr,BitVec.add_zero] <;> rfl
  have val1 : m1.regs.get? .x1 = some (c.caller) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,e.returnPtr,e.statePtr,BitVec.add_zero] <;> rfl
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
  obtain ⟨v9,k9⟩ : ∃ v, s.regs.get? .x9 = some v := by
    have h := e.total (.Regidx 9)
    change ((s.regs.get? .x9).map (fun x : Word => x)).isSome = true at h
    cases he : s.regs.get? .x9 with
    | none => rw [he] at h; contradiction
    | some x => exact ⟨x,rfl⟩
  have ptr2 : m2.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,e.returnPtr,e.statePtr,k9,BitVec.add_zero] <;> rfl
  have val2 : m2.regs.get? .x9 = some (v9) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,e.returnPtr,e.statePtr,k9,BitVec.add_zero] <;> rfl
  let m3 := storeAdvanced p c.base 2 m2 (c.frame+8) (v9)
  have ok2 : c.writable (c.frame+8) := .inl ⟨8,by decide,by decide,rfl⟩
  obtain ⟨h2,l3⟩ := l2.store (j:=3) (word:=v9) (ptr:=c.frame) (a:=c.frame+8) e
    (.Regidx 9) (.Regidx 2) 8 rfl ok2 (alignWrite e ok2) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr2))
    (reg9 _ _ ((prepare_read (by decide)).trans val2)) rfl
  have r2 : Recorded c (event c.base 2 (some (c.frame+8,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x2).map (fun y => (y + (8#64),8))) = _
    rw [ptr2]; rfl
  obtain ⟨v18,k18⟩ : ∃ v, s.regs.get? .x18 = some v := by
    have h := e.total (.Regidx 18)
    change ((s.regs.get? .x18).map (fun x : Word => x)).isSome = true at h
    cases he : s.regs.get? .x18 with
    | none => rw [he] at h; contradiction
    | some x => exact ⟨x,rfl⟩
  have ptr3 : m3.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,e.returnPtr,e.statePtr,k9,k18,BitVec.add_zero] <;> rfl
  have val3 : m3.regs.get? .x18 = some (v18) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,e.returnPtr,e.statePtr,k9,k18,BitVec.add_zero] <;> rfl
  let m4 := storeAdvanced p c.base 3 m3 (c.frame+16) (v18)
  have ok3 : c.writable (c.frame+16) := .inl ⟨16,by decide,by decide,rfl⟩
  obtain ⟨h3,l4⟩ := l3.store (j:=4) (word:=v18) (ptr:=c.frame) (a:=c.frame+16) e
    (.Regidx 18) (.Regidx 2) 16 rfl ok3 (alignWrite e ok3) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr3))
    (reg18 _ _ ((prepare_read (by decide)).trans val3)) rfl
  have r3 : Recorded c (event c.base 3 (some (c.frame+16,8))) m3 m4 := by
    apply h3.recorded
    change event c.base 3 ((m3.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr3]; rfl
  obtain ⟨v19,k19⟩ : ∃ v, s.regs.get? .x19 = some v := by
    have h := e.total (.Regidx 19)
    change ((s.regs.get? .x19).map (fun x : Word => x)).isSome = true at h
    cases he : s.regs.get? .x19 with
    | none => rw [he] at h; contradiction
    | some x => exact ⟨x,rfl⟩
  have ptr4 : m4.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,e.returnPtr,e.statePtr,k9,k18,k19,BitVec.add_zero] <;> rfl
  have val4 : m4.regs.get? .x19 = some (v19) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,e.returnPtr,e.statePtr,k9,k18,k19,BitVec.add_zero] <;> rfl
  let m5 := storeAdvanced p c.base 4 m4 (c.frame+24) (v19)
  have ok4 : c.writable (c.frame+24) := .inl ⟨24,by decide,by decide,rfl⟩
  obtain ⟨h4,l5⟩ := l4.store (j:=5) (word:=v19) (ptr:=c.frame) (a:=c.frame+24) e
    (.Regidx 19) (.Regidx 2) 24 rfl ok4 (alignWrite e ok4) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr4))
    (reg19 _ _ ((prepare_read (by decide)).trans val4)) rfl
  have r4 : Recorded c (event c.base 4 (some (c.frame+24,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr4]; rfl
  obtain ⟨v20,k20⟩ : ∃ v, s.regs.get? .x20 = some v := by
    have h := e.total (.Regidx 20)
    change ((s.regs.get? .x20).map (fun x : Word => x)).isSome = true at h
    cases he : s.regs.get? .x20 with
    | none => rw [he] at h; contradiction
    | some x => exact ⟨x,rfl⟩
  have ptr5 : m5.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,e.returnPtr,e.statePtr,k9,k18,k19,k20,BitVec.add_zero] <;> rfl
  have val5 : m5.regs.get? .x20 = some (v20) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,e.returnPtr,e.statePtr,k9,k18,k19,k20,BitVec.add_zero] <;> rfl
  let m6 := storeAdvanced p c.base 5 m5 (c.frame+32) (v20)
  have ok5 : c.writable (c.frame+32) := .inl ⟨32,by decide,by decide,rfl⟩
  obtain ⟨h5,l6⟩ := l5.store (j:=6) (word:=v20) (ptr:=c.frame) (a:=c.frame+32) e
    (.Regidx 20) (.Regidx 2) 32 rfl ok5 (alignWrite e ok5) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr5))
    (reg20 _ _ ((prepare_read (by decide)).trans val5)) rfl
  have r5 : Recorded c (event c.base 5 (some (c.frame+32,8))) m5 m6 := by
    apply h5.recorded
    change event c.base 5 ((m5.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr5]; rfl
  obtain ⟨v21,k21⟩ : ∃ v, s.regs.get? .x21 = some v := by
    have h := e.total (.Regidx 21)
    change ((s.regs.get? .x21).map (fun x : Word => x)).isSome = true at h
    cases he : s.regs.get? .x21 with
    | none => rw [he] at h; contradiction
    | some x => exact ⟨x,rfl⟩
  have ptr6 : m6.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,e.returnPtr,e.statePtr,k9,k18,k19,k20,k21,BitVec.add_zero] <;> rfl
  have val6 : m6.regs.get? .x21 = some (v21) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,e.returnPtr,e.statePtr,k9,k18,k19,k20,k21,BitVec.add_zero] <;> rfl
  let m7 := storeAdvanced p c.base 6 m6 (c.frame+40) (v21)
  have ok6 : c.writable (c.frame+40) := .inl ⟨40,by decide,by decide,rfl⟩
  obtain ⟨h6,l7⟩ := l6.store (j:=7) (word:=v21) (ptr:=c.frame) (a:=c.frame+40) e
    (.Regidx 21) (.Regidx 2) 40 rfl ok6 (alignWrite e ok6) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr6))
    (reg21 _ _ ((prepare_read (by decide)).trans val6)) rfl
  have r6 : Recorded c (event c.base 6 (some (c.frame+40,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [ptr6]; rfl
  obtain ⟨v22,k22⟩ : ∃ v, s.regs.get? .x22 = some v := by
    have h := e.total (.Regidx 22)
    change ((s.regs.get? .x22).map (fun x : Word => x)).isSome = true at h
    cases he : s.regs.get? .x22 with
    | none => rw [he] at h; contradiction
    | some x => exact ⟨x,rfl⟩
  have ptr7 : m7.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,e.returnPtr,e.statePtr,k9,k18,k19,k20,k21,k22,BitVec.add_zero] <;> rfl
  have val7 : m7.regs.get? .x22 = some (v22) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,e.returnPtr,e.statePtr,k9,k18,k19,k20,k21,k22,BitVec.add_zero] <;> rfl
  let m8 := storeAdvanced p c.base 7 m7 (c.frame+48) (v22)
  have ok7 : c.writable (c.frame+48) := .inl ⟨48,by decide,by decide,rfl⟩
  obtain ⟨h7,l8⟩ := l7.store (j:=8) (word:=v22) (ptr:=c.frame) (a:=c.frame+48) e
    (.Regidx 22) (.Regidx 2) 48 rfl ok7 (alignWrite e ok7) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr7))
    (reg22 _ _ ((prepare_read (by decide)).trans val7)) rfl
  have r7 : Recorded c (event c.base 7 (some (c.frame+48,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr7]; rfl

  have d1 : Delta p c.localMem.Contains s m1 := (Delta.refl _ _ s).same rfl
  have own1 := stackWord (a:=c.frame) e (show c.localWord (c.frame) from ⟨0,by decide,by decide,by simp [word]⟩)
  have d2 : Delta p c.localMem.Contains s m2 :=
    (Delta.word e d1 ok1 own1 c.caller).same rfl
  have same1 : loadWord p m2 = loadWord p (storeWord p m1 (c.frame) c.caller) :=
    sameRead _ rfl
  have own2 := stackWord (a:=c.frame+8) e (show c.localWord (c.frame+8) from ⟨8,by decide,by decide,rfl⟩)
  have d3 : Delta p c.localMem.Contains s m3 :=
    (Delta.word e d2 ok2 own2 v9).same rfl
  have same2 : loadWord p m3 = loadWord p (storeWord p m2 (c.frame+8) v9) :=
    sameRead _ rfl
  have own3 := stackWord (a:=c.frame+16) e (show c.localWord (c.frame+16) from ⟨16,by decide,by decide,rfl⟩)
  have d4 : Delta p c.localMem.Contains s m4 :=
    (Delta.word e d3 ok3 own3 v18).same rfl
  have same3 : loadWord p m4 = loadWord p (storeWord p m3 (c.frame+16) v18) :=
    sameRead _ rfl
  have own4 := stackWord (a:=c.frame+24) e (show c.localWord (c.frame+24) from ⟨24,by decide,by decide,rfl⟩)
  have d5 : Delta p c.localMem.Contains s m5 :=
    (Delta.word e d4 ok4 own4 v19).same rfl
  have same4 : loadWord p m5 = loadWord p (storeWord p m4 (c.frame+24) v19) :=
    sameRead _ rfl
  have own5 := stackWord (a:=c.frame+32) e (show c.localWord (c.frame+32) from ⟨32,by decide,by decide,rfl⟩)
  have d6 : Delta p c.localMem.Contains s m6 :=
    (Delta.word e d5 ok5 own5 v20).same rfl
  have same5 : loadWord p m6 = loadWord p (storeWord p m5 (c.frame+32) v20) :=
    sameRead _ rfl
  have own6 := stackWord (a:=c.frame+40) e (show c.localWord (c.frame+40) from ⟨40,by decide,by decide,rfl⟩)
  have d7 : Delta p c.localMem.Contains s m7 :=
    (Delta.word e d6 ok6 own6 v21).same rfl
  have same6 : loadWord p m7 = loadWord p (storeWord p m6 (c.frame+40) v21) :=
    sameRead _ rfl
  have own7 := stackWord (a:=c.frame+48) e (show c.localWord (c.frame+48) from ⟨48,by decide,by decide,rfl⟩)
  have d8 : Delta p c.localMem.Contains s m8 :=
    (Delta.word e d7 ok7 own7 v22).same rfl
  have same7 : loadWord p m8 = loadWord p (storeWord p m7 (c.frame+48) v22) :=
    sameRead _ rfl

  have backup : Backup c p s m8 := by
    constructor
    · have here : ∀ x, AtByte (c.frame) 8 x → c.owned x := by
        rintro x ⟨⟨j,hj⟩,rfl⟩; exact .inl (own1 j hj)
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
      rw [same7,preserved e ok7 here (by simpa [word] using stackDifferent c.frame 8 48 (by decide) (by decide) (by decide))]
      rw [same6,preserved e ok6 here (by simpa [word] using stackDifferent c.frame 8 40 (by decide) (by decide) (by decide))]
      rw [same5,preserved e ok5 here (by simpa [word] using stackDifferent c.frame 8 32 (by decide) (by decide) (by decide))]
      rw [same4,preserved e ok4 here (by simpa [word] using stackDifferent c.frame 8 24 (by decide) (by decide) (by decide))]
      rw [same3,preserved e ok3 here (by simpa [word] using stackDifferent c.frame 8 16 (by decide) (by decide) (by decide))]
      rw [same2,latest e _ ok2]
      exact k9
    · have here : ∀ x, AtByte (c.frame+16) 8 x → c.owned x := by
        rintro x ⟨⟨j,hj⟩,rfl⟩; exact .inl (own3 j hj)
      rw [same7,preserved e ok7 here (by simpa [word] using stackDifferent c.frame 16 48 (by decide) (by decide) (by decide))]
      rw [same6,preserved e ok6 here (by simpa [word] using stackDifferent c.frame 16 40 (by decide) (by decide) (by decide))]
      rw [same5,preserved e ok5 here (by simpa [word] using stackDifferent c.frame 16 32 (by decide) (by decide) (by decide))]
      rw [same4,preserved e ok4 here (by simpa [word] using stackDifferent c.frame 16 24 (by decide) (by decide) (by decide))]
      rw [same3,latest e _ ok3]
      exact k18
    · have here : ∀ x, AtByte (c.frame+24) 8 x → c.owned x := by
        rintro x ⟨⟨j,hj⟩,rfl⟩; exact .inl (own4 j hj)
      rw [same7,preserved e ok7 here (by simpa [word] using stackDifferent c.frame 24 48 (by decide) (by decide) (by decide))]
      rw [same6,preserved e ok6 here (by simpa [word] using stackDifferent c.frame 24 40 (by decide) (by decide) (by decide))]
      rw [same5,preserved e ok5 here (by simpa [word] using stackDifferent c.frame 24 32 (by decide) (by decide) (by decide))]
      rw [same4,latest e _ ok4]
      exact k19
    · have here : ∀ x, AtByte (c.frame+32) 8 x → c.owned x := by
        rintro x ⟨⟨j,hj⟩,rfl⟩; exact .inl (own5 j hj)
      rw [same7,preserved e ok7 here (by simpa [word] using stackDifferent c.frame 32 48 (by decide) (by decide) (by decide))]
      rw [same6,preserved e ok6 here (by simpa [word] using stackDifferent c.frame 32 40 (by decide) (by decide) (by decide))]
      rw [same5,latest e _ ok5]
      exact k20
    · have here : ∀ x, AtByte (c.frame+40) 8 x → c.owned x := by
        rintro x ⟨⟨j,hj⟩,rfl⟩; exact .inl (own6 j hj)
      rw [same7,preserved e ok7 here (by simpa [word] using stackDifferent c.frame 40 48 (by decide) (by decide) (by decide))]
      rw [same6,latest e _ ok6]
      exact k21
    · have here : ∀ x, AtByte (c.frame+48) 8 x → c.owned x := by
        rintro x ⟨⟨j,hj⟩,rfl⟩; exact .inl (own7 j hj)
      rw [same7,latest e _ ok7]
      exact k22

  have initSnap : Snapshot c.q c.v (view c p m8) := by
    apply e.fields.change e.valid
    intro i hi
    exact d8.read e (fun _ h => .inl h) (fun _ h => .inr (statePart e hi h))
      (fun _ h => e.disjoint _ (statePart e hi h))
  have src8 : m8.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,e.returnPtr,e.statePtr,k9,k18,k19,k20,k21,k22,BitVec.add_zero] <;> rfl
  have ex8 := Observed.RISCV64.execute_addi (prepared c.base 8 m8) _ (.Regidx 10) (.Regidx 9) 0 _
    (reg10 _ _ ((prepare_read (by decide)).trans src8)) (put9 _ _)
  let m9 := advanceRegister c.base 8 m8 .x9 (c.state+0#64)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x9 (c.state+0#64) rfl (by decide) rfl ex8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  have ptr9 : m9.regs.get? .x9 = some (c.state) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,e.returnPtr,e.statePtr,k9,k18,k19,k20,k21,k22,BitVec.add_zero] <;> rfl
  have ok9 : c.readable (c.state+1328) 8 := ⟨rfl,.inr ⟨_,e.valid.control .peers,rfl⟩⟩
  have read9 : loadWord p m9 (c.state+1328) = word c.q.peers := by
    rw [sameRead p (show m9.mem = m8.mem from rfl)]
    exact initSnap.control .peers
  let m10 := advanceRegister c.base 9 m9 .x18 (word c.q.peers)
  obtain ⟨h9,l10⟩ := l9.load (j:=10) (ptr:=c.state) (a:=c.state+1328) (word:=word c.q.peers) e
    (.Regidx 9) (.Regidx 18) 1328 .x18 id rfl ok9 (alignRead e ok9) rfl
    (reg9 _ _ ((prepare_read (by decide)).trans ptr9))
    read9 put18 rfl (by decide) rfl
  have r9 : Recorded c (event c.base 9 (some (c.state+1328,8))) m9 m10 := by
    apply h9.recorded
    change event c.base 9 ((m9.regs.get? .x9).map (fun y => (y + (1328#64),8))) = _
    rw [ptr9]; rfl
  have lhs10 : m10.regs.get? .x9 = some (c.state) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,e.returnPtr,e.statePtr,k9,k18,k19,k20,k21,k22,BitVec.add_zero] <;> rfl
  have rhs10 : m10.regs.get? .x18 = some (word c.q.peers) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,e.returnPtr,e.statePtr,k9,k18,k19,k20,k21,k22,BitVec.add_zero] <;> rfl
  have ex10 := Observed.RISCV64.execute_add (prepared c.base 10 m10) _ (.Regidx 18) (.Regidx 9) (.Regidx 18) _ _
    (reg9 _ _ ((prepare_read (by decide)).trans lhs10)) (reg18 _ _ ((prepare_read (by decide)).trans rhs10)) (put18 _ _)
  let m11 := advanceRegister c.base 10 m10 .x18 (c.state + word c.q.peers)
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x18 (c.state + word c.q.peers) rfl (by decide) rfl ex10
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
  have ptr11 : m11.regs.get? .x9 = some (c.state) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,e.returnPtr,e.statePtr,k9,k18,k19,k20,k21,k22,BitVec.add_zero] <;> rfl
  have ok11 : c.readable (c.state+1336) 8 := ⟨rfl,.inr ⟨_,e.valid.control .peerCount,rfl⟩⟩
  have read11 : loadWord p m11 (c.state+1336) = word c.q.peerCount := by
    rw [sameRead p (show m11.mem = m8.mem from rfl)]
    exact initSnap.control .peerCount
  let m12 := advanceRegister c.base 11 m11 .x19 (word c.q.peerCount)
  obtain ⟨h11,l12⟩ := l11.load (j:=12) (ptr:=c.state) (a:=c.state+1336) (word:=word c.q.peerCount) e
    (.Regidx 9) (.Regidx 19) 1336 .x19 id rfl ok11 (alignRead e ok11) rfl
    (reg9 _ _ ((prepare_read (by decide)).trans ptr11))
    read11 put19 rfl (by decide) rfl
  have r11 : Recorded c (event c.base 11 (some (c.state+1336,8))) m11 m12 := by
    apply h11.recorded
    change event c.base 11 ((m11.regs.get? .x9).map (fun y => (y + (1336#64),8))) = _
    rw [ptr11]; rfl
  have ptr12 : m12.regs.get? .x9 = some (c.state) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,e.returnPtr,e.statePtr,k9,k18,k19,k20,k21,k22,BitVec.add_zero] <;> rfl
  have ok12 : c.readable (c.state+1360) 8 := ⟨rfl,.inr ⟨_,e.valid.control .rows,rfl⟩⟩
  have read12 : loadWord p m12 (c.state+1360) = word c.q.rows := by
    rw [sameRead p (show m12.mem = m8.mem from rfl)]
    exact initSnap.control .rows
  let m13 := advanceRegister c.base 12 m12 .x22 (word c.q.rows)
  obtain ⟨h12,l13⟩ := l12.load (j:=13) (ptr:=c.state) (a:=c.state+1360) (word:=word c.q.rows) e
    (.Regidx 9) (.Regidx 22) 1360 .x22 id rfl ok12 (alignRead e ok12) rfl
    (reg9 _ _ ((prepare_read (by decide)).trans ptr12))
    read12 put22 rfl (by decide) rfl
  have r12 : Recorded c (event c.base 12 (some (c.state+1360,8))) m12 m13 := by
    apply h12.recorded
    change event c.base 12 ((m12.regs.get? .x9).map (fun y => (y + (1360#64),8))) = _
    rw [ptr12]; rfl
  have lhs13 : m13.regs.get? .x9 = some (c.state) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,e.returnPtr,e.statePtr,k9,k18,k19,k20,k21,k22,BitVec.add_zero] <;> rfl
  have rhs13 : m13.regs.get? .x22 = some (word c.q.rows) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,e.returnPtr,e.statePtr,k9,k18,k19,k20,k21,k22,BitVec.add_zero] <;> rfl
  have ex13 := Observed.RISCV64.execute_add (prepared c.base 13 m13) _ (.Regidx 22) (.Regidx 9) (.Regidx 22) _ _
    (reg9 _ _ ((prepare_read (by decide)).trans lhs13)) (reg22 _ _ ((prepare_read (by decide)).trans rhs13)) (put22 _ _)
  let m14 := advanceRegister c.base 13 m13 .x22 (c.state + word c.q.rows)
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x22 (c.state + word c.q.rows) rfl (by decide) rfl ex13
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  have seg : Segment c.base c.caller s (traceAt c.base c.state c.frame c.q .start) m14 :=
    r0 (r1 (r2 (r3 (r4 (r5 (r6 (r7 (r8 (r9 (r10 (r11 (r12 (r13 (.done _))))))))))))))
  have fr : Frame c p s m8 c.v := ⟨l8.stable,d8.widen (fun _ h => .inl h),backup,initSnap⟩
  refine ⟨m14,⟨m14,seg,rfl⟩,fr.same l14.stable rfl,l14.pc,?_,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,e.returnPtr,e.statePtr,k9,k18,k19,k20,k21,k22,BitVec.add_zero,peer,row,Nat.zero_mul,Nat.add_zero,Nat.sub_zero] <;> rfl
  · simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,e.returnPtr,e.statePtr,k9,k18,k19,k20,k21,k22,BitVec.add_zero,peer,row,Nat.zero_mul,Nat.add_zero,Nat.sub_zero] <;> rfl
  · simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,e.returnPtr,e.statePtr,k9,k18,k19,k20,k21,k22,BitVec.add_zero,peer,row,Nat.zero_mul,Nat.add_zero,Nat.sub_zero] <;> rfl
  · simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,e.returnPtr,e.statePtr,k9,k18,k19,k20,k21,k22,BitVec.add_zero,peer,row,Nat.zero_mul,Nat.add_zero,Nat.sub_zero] <;> rfl
  · simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,e.returnPtr,e.statePtr,k9,k18,k19,k20,k21,k22,BitVec.add_zero,peer,row,Nat.zero_mul,Nat.add_zero,Nat.sub_zero] <;> rfl

end Libp2p.ScoreDecay.RISCV64
