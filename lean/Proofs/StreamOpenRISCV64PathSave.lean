import Proofs.StreamOpenRISCV64Literal
import Proofs.StreamOpenRISCV64Initial
import Proofs.StreamOpenRISCV64Ranges
noncomputable section
namespace Libp2p.StreamOpen.RISCV64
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

variable {m n : Machine}


theorem stepSave (e : Boundary c p s)   :
    ∃ u, Segment c.base c.caller s (savePath c) u ∧ Live c p s u (if quic c.q then 19 else 12) ∧
      u.mem = (initial c p s).mem ∧ u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x10 = some (c.state) ∧ u.regs.get? .x13 = some (c.state+conn c.q) ∧ u.regs.get? .x14 = some (c.q.flags) ∧ u.regs.get? .x15 = some (0#64) := by
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack := by
    rw [prepare_read (by decide)]; exact e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-208#12) input
  have adjust : c.stack + (-208#12).signExtend 64 = c.frame := by
    rw [Call.frame,BitVec.sub_eq_add_neg]; rfl
  rw [adjust] at ex
  let m1 := advanceRegister c.base 0 s .x2 c.frame
  obtain ⟨first,l1⟩ := l0.writeReg (j := 1) e .x2 c.frame rfl (by decide) rfl ex
  have r0 : Recorded c (event c.base 0) s m1 := first.recorded rfl
  have ptr1 : m1.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,e.statePtr,e.requestPtr,e.returnPtr,e.actionPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  have val1 : m1.regs.get? .x1 = some (c.caller) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,e.statePtr,e.requestPtr,e.returnPtr,e.actionPtr,e.stackPtr,BitVec.add_zero] <;> rfl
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
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,e.statePtr,e.requestPtr,e.returnPtr,e.actionPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  have val2 : m2.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,e.statePtr,e.requestPtr,e.returnPtr,e.actionPtr,e.stackPtr,BitVec.add_zero] <;> rfl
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
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,e.statePtr,e.requestPtr,e.returnPtr,e.actionPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  have val3 : m3.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,e.statePtr,e.requestPtr,e.returnPtr,e.actionPtr,e.stackPtr,BitVec.add_zero] <;> rfl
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
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,e.statePtr,e.requestPtr,e.returnPtr,e.actionPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  have val4 : m4.regs.get? .x12 = some (c.actions) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,e.statePtr,e.requestPtr,e.returnPtr,e.actionPtr,e.stackPtr,BitVec.add_zero] <;> rfl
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
  have ptr5 : m5.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,e.statePtr,e.requestPtr,e.returnPtr,e.actionPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  have ok5 : c.readable (c.request) 8 := ⟨rfl,.inr (.inl rfl)⟩
  have read5 : loadWord p m5 (c.request) = conn c.q := by
    have d : Delta p c.localMem.Contains s m5 := (spillChange e).same rfl
    have eq := requestAt e (d.widen (fun _ g => .inl g)) 0 (by decide)
    simp [word] at eq
    exact eq.trans e.inputs.connection
  let m6 := advanceRegister c.base 5 m5 .x13 (conn c.q)
  obtain ⟨h5,l6⟩ := l5.load (j:=6) (ptr:=c.request) (a:=c.request) (word:=conn c.q) e
    (.Regidx 11) (.Regidx 13) 0 .x13 id rfl ok5 (alignRead e ok5) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans ptr5))
    read5 put13 rfl (by decide) rfl
  have r5 : Recorded c (event c.base 5 (some (c.request,8))) m5 m6 := by
    apply h5.recorded
    change event c.base 5 ((m5.regs.get? .x11).map (fun y => (y + (0#64),8))) = _
    rw [ptr5]; simp
  have ptr6 : m6.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,e.statePtr,e.requestPtr,e.returnPtr,e.actionPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  have val6 : m6.regs.get? .x13 = some (conn c.q) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,e.statePtr,e.requestPtr,e.returnPtr,e.actionPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  let m7 := storeAdvanced p c.base 6 m6 (c.frame+48) (conn c.q)
  have ok6 : c.writable (c.frame+48) := (.inl ⟨48,by decide,by decide,rfl⟩ : c.writable (c.frame+48))
  obtain ⟨h6,l7⟩ := l6.store (j:=7) (word:=conn c.q) (ptr:=c.frame) (a:=c.frame+48) e
    (.Regidx 13) (.Regidx 2) 48 rfl ok6 (alignWrite e ok6) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr6))
    (reg13 _ _ ((prepare_read (by decide)).trans val6)) rfl
  have r6 : Recorded c (event c.base 6 (some (c.frame+48,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr6]; rfl
  have lhs7 : m7.regs.get? .x13 = some (conn c.q) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,e.statePtr,e.requestPtr,e.returnPtr,e.actionPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  have rhs7 : m7.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,e.statePtr,e.requestPtr,e.returnPtr,e.actionPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  have ex7 := Observed.RISCV64.execute_add (prepared c.base 7 m7) _ (.Regidx 10) (.Regidx 13) (.Regidx 13) _ _
    (reg13 _ _ ((prepare_read (by decide)).trans lhs7)) (reg10 _ _ ((prepare_read (by decide)).trans rhs7)) (put13 _ _)
  rw [show (conn c.q) + (c.state) = c.state+conn c.q from BitVec.add_comm _ _] at ex7
  let m8 := advanceRegister c.base 7 m7 .x13 (c.state+conn c.q)
  obtain ⟨h7,l8⟩ := l7.writeReg (j:=8) e .x13 (c.state+conn c.q) rfl (by decide) rfl ex7
  have r7 : Recorded c (event c.base 7) m7 m8 := h7.recorded rfl
  have ptr8 : m8.regs.get? .x13 = some (c.state+conn c.q) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,e.statePtr,e.requestPtr,e.returnPtr,e.actionPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  have ok8 : c.readable (c.state+conn c.q+8) 8 := ⟨rfl,.inl (connWrite e 8 (by decide) (by decide))⟩
  have read8 : loadWord p m8 (c.state+conn c.q+8) = c.q.flags := by
    have h : Delta p c.localMem.Contains s m8 := (initLocal e).same rfl
    exact (Delta.read e h (fun _ h => .inl h) (a:=c.state+conn c.q+8)
      (fun _ a => .inr (.inl (connPart e 8 (by decide) a)))
      (fun _ a g => e.disjoint _ (connPart e 8 (by decide) a) g)).trans (e.inputs.flags)
  let m9 := advanceRegister c.base 8 m8 .x14 (c.q.flags)
  obtain ⟨h8,l9⟩ := l8.load (j:=9) (ptr:=c.state+conn c.q) (a:=c.state+conn c.q+8) (word:=c.q.flags) e
    (.Regidx 13) (.Regidx 14) 8 .x14 id rfl ok8 (alignRead e ok8) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr8))
    read8 put14 rfl (by decide) rfl
  have r8 : Recorded c (event c.base 8 (some (c.state+conn c.q+8,8))) m8 m9 := by
    apply h8.recorded
    change event c.base 8 ((m8.regs.get? .x13).map (fun y => (y + (8#64),8))) = _
    rw [ptr8]; rfl
  have ex9 := Observed.RISCV64.execute_addi (prepared c.base 9 m9) _ (.Regidx 0) (.Regidx 15) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 9 m9) = .ok 0#64 _ from rfl) (put15 _ _)
  let m10 := advanceRegister c.base 9 m9 .x15 (0#64)
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x15 (0#64) rfl (by decide) rfl ex9
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  have src10 : m10.regs.get? .x14 = some (c.q.flags) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,e.statePtr,e.requestPtr,e.returnPtr,e.actionPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  have ex10 := ShellSize.RISCV64.execute_andi (prepared c.base 10 m10) _ (.Regidx 14) (.Regidx 16) 1024 _
    (reg14 _ _ ((prepare_read (by decide)).trans src10)) (put16 _ _)
  let m11 := advanceRegister c.base 10 m10 .x16 (c.q.flags &&& 1024)
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x16 (c.q.flags &&& 1024) rfl (by decide) rfl ex10
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
  have bl : m11.regs.get? .x16 = some (c.q.flags &&& 1024) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,e.statePtr,e.requestPtr,e.returnPtr,e.actionPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  let m12 := go c.base 11 19 m11 (c.q.flags &&& 1024 ≠ 0#64)
  obtain ⟨h11,l12⟩ := l11.choose (j:=19) (k:=12) e rfl (c.q.flags &&& 1024 ≠ 0#64) (branch11 e l11 bl)
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  refine ⟨m12,r0 (r1 (r2 (r3 (r4 (r5 (r6 (r7 (r8 (r9 (r10 (r11 (.done _)))))))))))),l12,go_mem _ _ _ _ _,?_,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,e.statePtr,e.requestPtr,e.returnPtr,e.actionPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,e.statePtr,e.requestPtr,e.returnPtr,e.actionPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,e.statePtr,e.requestPtr,e.returnPtr,e.actionPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,e.statePtr,e.requestPtr,e.returnPtr,e.actionPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,e.statePtr,e.requestPtr,e.returnPtr,e.actionPtr,e.stackPtr,BitVec.add_zero] <;> rfl

end Libp2p.StreamOpen.RISCV64
