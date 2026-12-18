import Proofs.StreamOpenRISCV64Literal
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

def configured (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (selected c p s) (c.state+slot c.q+24) 3

theorem configuredDelta (e : Boundary c p s) (nz : slot c.q ≠ 0)
    (st : Delta p c.rest (spills c p s) (allocated c p s)) :
    Delta p c.rest (spills c p s) (configured c p s) := by
  have h := packet e st 48 (by decide) (by decide) (by decide) (slot c.q)
  exact Delta.set e h (slotWrite e nz 24 (by decide) (by decide)) (fun _ h => .inr (.inl (slotPart e nz 24 (by decide) h))) (3)

theorem stepConfigure (e : Boundary c p s) (nz : slot c.q ≠ 0) (l27 : Live c p s t 27) (mem : t.mem = (allocated c p s).mem) (st : Delta p c.rest (spills c p s) t)
    (k2 : t.regs.get? .x2 = some (c.frame))
    (k13 : t.regs.get? .x13 = some (slot c.q)) :
    ∃ u, Segment c.base c.caller t (configurePath c) u ∧ Live c p s u 33 ∧
      u.mem = (configured c p s).mem ∧ u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x10 = some (c.state) ∧ u.regs.get? .x13 = some (c.state+slot c.q) ∧ u.regs.get? .x14 = some (c.request) := by
  let m27 := t
  have ptr27 : m27.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k13,BitVec.add_zero] <;> rfl
  have ok27 : c.readable (c.frame+16) 8 := ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  have read27 : loadWord p m27 (c.frame+16) = c.state := by
    exact keep16 e st
  let m28 := advanceRegister c.base 27 m27 .x10 (c.state)
  obtain ⟨h27,l28⟩ := l27.load (j:=28) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok27 (alignRead e ok27) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr27))
    read27 put10 rfl (by decide) rfl
  have r27 : Recorded c (event c.base 27 (some (c.frame+16,8))) m27 m28 := by
    apply h27.recorded
    change event c.base 27 ((m27.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr27]; rfl
  have ptr28 : m28.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k13,BitVec.add_zero] <;> rfl
  have ok28 : c.readable (c.frame+24) 8 := ⟨rfl,.inl (.inl ⟨24,by decide,by decide,rfl⟩ : c.writable (c.frame+24))⟩
  have read28 : loadWord p m28 (c.frame+24) = c.request := by
    exact keep24 e (st.same rfl)
  let m29 := advanceRegister c.base 28 m28 .x14 (c.request)
  obtain ⟨h28,l29⟩ := l28.load (j:=29) (ptr:=c.frame) (a:=c.frame+24) (word:=c.request) e
    (.Regidx 2) (.Regidx 14) 24 .x14 id rfl ok28 (alignRead e ok28) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr28))
    read28 put14 rfl (by decide) rfl
  have r28 : Recorded c (event c.base 28 (some (c.frame+24,8))) m28 m29 := by
    apply h28.recorded
    change event c.base 28 ((m28.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr28]; rfl
  have ptr29 : m29.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m29,m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k13,BitVec.add_zero] <;> rfl
  have val29 : m29.regs.get? .x13 = some (slot c.q) := by
    simp (disch := decide) only [m29,m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k13,BitVec.add_zero] <;> rfl
  let m30 := storeAdvanced p c.base 29 m29 (c.frame+48) (slot c.q)
  have ok29 : c.writable (c.frame+48) := (.inl ⟨48,by decide,by decide,rfl⟩ : c.writable (c.frame+48))
  obtain ⟨h29,l30⟩ := l29.store (j:=30) (word:=slot c.q) (ptr:=c.frame) (a:=c.frame+48) e
    (.Regidx 13) (.Regidx 2) 48 rfl ok29 (alignWrite e ok29) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr29))
    (reg13 _ _ ((prepare_read (by decide)).trans val29)) rfl
  have r29 : Recorded c (event c.base 29 (some (c.frame+48,8))) m29 m30 := by
    apply h29.recorded
    change event c.base 29 ((m29.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr29]; rfl
  have lhs30 : m30.regs.get? .x13 = some (slot c.q) := by
    simp (disch := decide) only [m30,m29,m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k13,BitVec.add_zero] <;> rfl
  have rhs30 : m30.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m30,m29,m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k13,BitVec.add_zero] <;> rfl
  have ex30 := Observed.RISCV64.execute_add (prepared c.base 30 m30) _ (.Regidx 10) (.Regidx 13) (.Regidx 13) _ _
    (reg13 _ _ ((prepare_read (by decide)).trans lhs30)) (reg10 _ _ ((prepare_read (by decide)).trans rhs30)) (put13 _ _)
  rw [show (slot c.q) + (c.state) = c.state+slot c.q from BitVec.add_comm _ _] at ex30
  let m31 := advanceRegister c.base 30 m30 .x13 (c.state+slot c.q)
  obtain ⟨h30,l31⟩ := l30.writeReg (j:=31) e .x13 (c.state+slot c.q) rfl (by decide) rfl ex30
  have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
  have ex31 := Observed.RISCV64.execute_addi (prepared c.base 31 m31) _ (.Regidx 0) (.Regidx 15) 3 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 31 m31) = .ok 0#64 _ from rfl) (put15 _ _)
  let m32 := advanceRegister c.base 31 m31 .x15 (3#64)
  obtain ⟨h31,l32⟩ := l31.writeReg (j:=32) e .x15 (3#64) rfl (by decide) rfl ex31
  have r31 : Recorded c (event c.base 31) m31 m32 := h31.recorded rfl
  have ptr32 : m32.regs.get? .x13 = some (c.state+slot c.q) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k13,BitVec.add_zero] <;> rfl
  have val32 : m32.regs.get? .x15 = some (3#64) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k13,BitVec.add_zero] <;> rfl
  let m33 := storeAdvanced p c.base 32 m32 (c.state+slot c.q+24) (3#64)
  have ok32 : c.writable (c.state+slot c.q+24) := (slotWrite e nz 24 (by decide) (by decide))
  obtain ⟨h32,l33⟩ := l32.store (j:=33) (word:=3#64) (ptr:=c.state+slot c.q) (a:=c.state+slot c.q+24) e
    (.Regidx 15) (.Regidx 13) 24 rfl ok32 (alignWrite e ok32) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr32))
    (reg15 _ _ ((prepare_read (by decide)).trans val32)) rfl
  have r32 : Recorded c (event c.base 32 (some (c.state+slot c.q+24,8))) m32 m33 := by
    apply h32.recorded
    change event c.base 32 ((m32.regs.get? .x13).map (fun y => (y + (24#64),8))) = _
    rw [ptr32]; rfl
  refine ⟨m33,r27 (r28 (r29 (r30 (r31 (r32 (.done _)))))),l33,(storeEq (storeEq mem (c.frame+48) (slot c.q) p) (c.state+slot c.q+24) (3#64) p),?_,?_,?_,?_⟩
  · simp (disch := decide) only [m33,m32,m31,m30,m29,m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k13,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m33,m32,m31,m30,m29,m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k13,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m33,m32,m31,m30,m29,m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k13,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m33,m32,m31,m30,m29,m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k13,BitVec.add_zero] <;> rfl

end Libp2p.StreamOpen.RISCV64
