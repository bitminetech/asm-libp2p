import Proofs.OnOpenStreamRISCV64Ranges
noncomputable section
namespace Libp2p.OnOpenStream.RISCV64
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
    ∃ u, Segment c.base c.caller s (savePath c) u ∧ Stable p s u ∧ lookupArgs c p s u := by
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
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  have val1 : m1.regs.get? .x1 = some (c.caller) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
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
  have ptr2 : m2.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  have val2 : m2.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  let m3 := storeAdvanced p c.base 2 m2 (c.frame+16) (c.state)
  have ok2 : c.writable (c.frame+16) := (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))
  obtain ⟨h2,l3⟩ := l2.store (j:=3) (word:=c.state) (ptr:=c.frame) (a:=c.frame+16) e
    (.Regidx 10) (.Regidx 2) 16 rfl ok2 (alignWrite e ok2) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr2))
    (reg10 _ _ ((prepare_read (by decide)).trans val2)) rfl
  have r2 : Recorded c (event c.base 2 (some (c.frame+16,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr2]; rfl
  have ptr3 : m3.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  have val3 : m3.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  let m4 := storeAdvanced p c.base 3 m3 (c.frame+24) (c.request)
  have ok3 : c.writable (c.frame+24) := (.inl ⟨24,by decide,by decide,rfl⟩ : c.writable (c.frame+24))
  obtain ⟨h3,l4⟩ := l3.store (j:=4) (word:=c.request) (ptr:=c.frame) (a:=c.frame+24) e
    (.Regidx 11) (.Regidx 2) 24 rfl ok3 (alignWrite e ok3) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr3))
    (reg11 _ _ ((prepare_read (by decide)).trans val3)) rfl
  have r3 : Recorded c (event c.base 3 (some (c.frame+24,8))) m3 m4 := by
    apply h3.recorded
    change event c.base 3 ((m3.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr3]; rfl
  have ptr4 : m4.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  have val4 : m4.regs.get? .x12 = some (c.actions) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  let m5 := storeAdvanced p c.base 4 m4 (c.frame+32) (c.actions)
  have ok4 : c.writable (c.frame+32) := (.inl ⟨32,by decide,by decide,rfl⟩ : c.writable (c.frame+32))
  obtain ⟨h4,l5⟩ := l4.store (j:=5) (word:=c.actions) (ptr:=c.frame) (a:=c.frame+32) e
    (.Regidx 12) (.Regidx 2) 32 rfl ok4 (alignWrite e ok4) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr4))
    (reg12 _ _ ((prepare_read (by decide)).trans val4)) rfl
  have r4 : Recorded c (event c.base 4 (some (c.frame+32,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr4]; rfl
  have ex5 := Observed.RISCV64.execute_addi (prepared c.base 5 m5) _ (.Regidx 0) (.Regidx 13) 6 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 5 m5) = .ok 0#64 _ from rfl) (put13 _ _)
  let m6 := advanceRegister c.base 5 m5 .x13 (6#64)
  obtain ⟨h5,l6⟩ := l5.writeReg (j:=6) e .x13 (6#64) rfl (by decide) rfl ex5
  have r5 : Recorded c (event c.base 5) m5 m6 := h5.recorded rfl
  have ptr6 : m6.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  have val6 : m6.regs.get? .x13 = some (6#64) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  let m7 := storeAdvanced p c.base 6 m6 (c.frame+40) (6#64)
  have ok6 : c.writable (c.frame+40) := (.inl ⟨40,by decide,by decide,rfl⟩ : c.writable (c.frame+40))
  obtain ⟨h6,l7⟩ := l6.store (j:=7) (word:=6#64) (ptr:=c.frame) (a:=c.frame+40) e
    (.Regidx 13) (.Regidx 2) 40 rfl ok6 (alignWrite e ok6) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr6))
    (reg13 _ _ ((prepare_read (by decide)).trans val6)) rfl
  have r6 : Recorded c (event c.base 6 (some (c.frame+40,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [ptr6]; rfl
  have src7 : m7.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  have ex7 := Observed.RISCV64.execute_addi (prepared c.base 7 m7) _ (.Regidx 11) (.Regidx 11) 16 _
    (reg11 _ _ ((prepare_read (by decide)).trans src7)) (put11 _ _)
  let m8 := advanceRegister c.base 7 m7 .x11 (c.request+16)
  obtain ⟨h7,l8⟩ := l7.writeReg (j:=8) e .x11 (c.request+16) rfl (by decide) rfl ex7
  have r7 : Recorded c (event c.base 7) m7 m8 := h7.recorded rfl
  have src8 : m8.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  have ex8 := Observed.RISCV64.execute_addi (prepared c.base 8 m8) _ (.Regidx 2) (.Regidx 12) 72 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src8)) (put12 _ _)
  let m9 := advanceRegister c.base 8 m8 .x12 (c.frame+72)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x12 (c.frame+72) rfl (by decide) rfl ex8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  let m10 := enterLookup c.base m9
  obtain ⟨h9,stable⟩ := transferLookup e l9
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  refine ⟨m10,r0 (r1 (r2 (r3 (r4 (r5 (r6 (r7 (r8 (r9 (.done _)))))))))),stable,⟨?_,?_,?_,?_,?_⟩,?_,rfl⟩
  · exact read_put _ _ _
  · unfold m10 enterLookup
    rw [read_put_other _ _ _ _ (by decide),read_put,linkLookup]
  · simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,e.actionPtr,BitVec.add_zero] <;> rfl

end Libp2p.OnOpenStream.RISCV64
