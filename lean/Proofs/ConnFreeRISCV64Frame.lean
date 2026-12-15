import Proofs.MuxRstRISCV64Boundary
import Proofs.ConnFreeRISCV64Recorded
import Requirements.ConnFreeRISCV64Equal
import Proofs.HeapFreeRISCV64Equal

noncomputable section
namespace Libp2p.ConnFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 320000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem frame_aligned (h : c.stack.toNat % 16 = 0) : c.frame.toNat % 8 = 0 := by
  unfold Call.frame; bv_omega

theorem slot_aligned (e : Boundary c p s) : c.slot.toNat % 8 = 0 :=
  aligned_offset _ 8 (frame_aligned e.stackAligned) (by decide)

theorem dataOK (e : Boundary c p s) : c.writable (c.record+128) :=
  .inr (.inr ⟨_,dataSlot e.valid,(dataAddr _ _).symm⟩)

theorem dataAligned (e : Boundary c p s) : (c.record+128).toNat % 8 = 0 := by
  change (record c.state c.q+128).toNat % 8 = 0
  rw [← dataAddr]
  exact aligned_offset _ _ e.stateAligned (dataSlot e.valid).1

theorem flagOwned (e : Boundary c p s) (i : Nat) (h : i < 4) :
    c.owned (address (c.record+4) i) := by
  left
  change c.heap.Contains (address (address (address c.state c.q.slot) 4) i)
  unfold address word HeapFree.word
  rw [address_offset,address_offset]
  have := e.valid.limit
  exact region_contains_offset _ e.heapValid _
    (show c.q.slot+(4 + i) < c.q.heap.extent by unfold HeapFree.Request.extent; omega)

theorem heapByte (e : Boundary c p s) {x : Nat} (h : HeapFree.Slot c.q.heap x)
    {j : Nat} (hj : j < 8) : c.heap.Contains (address (c.state+word x) j) := by
  change c.heap.Contains (address (address c.state x) j)
  unfold address word HeapFree.word
  rw [address_offset]
  exact region_contains_offset _ e.heapValid _ (show x+j < c.q.heap.extent by have := h.2; omega)

theorem frameByte (e : Boundary c p s) {i : Nat} (h : i < 8) :
    c.localMem.Contains (address c.frame i) :=
  region_contains_offset _ e.frameValid _ (show i < 16 by omega)

theorem slotByte (e : Boundary c p s) {i : Nat} (h : i < 8) :
    c.localMem.Contains (address c.slot i) := by
  change c.localMem.Contains (address (address c.frame 8) i)
  unfold address word HeapFree.word
  rw [address_offset]
  exact region_contains_offset _ e.frameValid _ (show 8 + i < 16 by omega)

theorem countOK (e : Boundary c p s) : c.writable (c.state+1584) :=
  .inr (.inr ⟨_,countSlot e.valid,rfl⟩)

theorem savedOutside (e : Boundary c p s) {a : Address}
    (stk : ∀ i < 8, a ≠ p.physical (address c.frame i))
    (data : ∀ i < 8, a ≠ p.physical (address (c.record+128) i))
    (flag : ∀ i < 4, a ≠ p.physical (address (c.record+4) i))
    (cnt : ∀ i < 8, a ≠ p.physical (address (c.state+1584) i))
    (arg : ∀ i < 8, a ≠ p.physical (address c.slot i)) :
    (saved c p s).mem[a.toNat]? = s.mem[a.toNat]? := by
  unfold saved debit clear spills storeWord zero32
  rw [← show c.record = record c.state c.q from rfl]
  rw [ShellPollSet.RISCV64.patchWord_outside _ _ _ _ (fun i hi eq =>
    arg i hi (eq.trans (e.contiguous _ (.inr (.inl rfl)) _ hi).symm)),
    ShellPollSet.RISCV64.patchWord_outside _ _ _ _ (fun i hi eq =>
      cnt i hi (eq.trans (e.contiguous _ (countOK e) _ hi).symm)),
    MuxRst.RISCV64.patchU32_outside _ _ _ _ (fun i hi eq => flag i hi (eq.trans (e.flagContiguous _ hi).symm)),
    ShellPollSet.RISCV64.patchWord_outside _ _ _ _ (fun i hi eq =>
      data i hi (eq.trans (e.contiguous _ (dataOK e) _ hi).symm))]
  exact ShellPollSet.RISCV64.patchWord_outside _ _ _ _ (fun i hi eq =>
    stk i hi (eq.trans (e.contiguous _ (.inl rfl) _ hi).symm))

theorem outside (e : Boundary c p s) : Footprint c p s (saved c p s) :=
  fun _ h => savedOutside e (fun _ hi => h _ (.inr (frameByte e hi)))
    (fun _ hi => h _ (wordOwned e (dataOK e) _ hi)) (fun _ hi => h _ (flagOwned e _ hi))
    (fun _ hi => h _ (wordOwned e (countOK e) _ hi))
    (fun _ hi => h _ (.inr (slotByte e hi)))

theorem savedInputs (e : Boundary c p s) :
    HeapFree.Inputs (loadWord p (saved c p s)) c.state c.slot c.q.heap := by
  unfold HeapFree.Inputs
  constructor
  · unfold loadWord saved storeWord
    exact mapped_saved_word p (debit (storeWord p) c.state c.q (clear (storeWord p) (zero32 p) c.state c.q (spills c p s)))
      c.slot c.q.heap.offset (e.contiguous _ (.inr (.inl rfl)))
  intro x hx
  unfold loadWord
  refine (mapped_equal 8 ?_).trans (e.inputs.2.2.2 x hx)
  intro i hi
  have bytex := heapByte e (HeapFree.totalSlots e.valid.heap x hx) hi
  change ((saved c p s).mem[(p.physical _).toNat]?).getD 0 = (s.mem[(p.physical _).toNat]?).getD 0
  apply congrArg (fun v : Option (BitVec 8) => v.getD 0)
  apply savedOutside e
  · intro j hj eq
    exact e.disjoint _ bytex ((e.injective _ _ (.inl bytex) (.inr (frameByte e hj)) eq).symm ▸ frameByte e hj)
  · intro j hj eq
    have bad := e.injective _ _ (.inl bytex) (wordOwned e (dataOK e) _ hj) eq
    apply fieldApart e.valid hx c.state hi (show 128+j < 1680 by omega)
    simpa only [Call.record,address,word,HeapFree.word,BitVec.ofNat_add,BitVec.add_assoc] using bad
  · intro j hj eq
    have bad := e.injective _ _ (.inl bytex) (flagOwned e _ hj) eq
    apply fieldApart e.valid hx c.state hi (show 4+j < 1680 by omega)
    simpa only [Call.record,address,word,HeapFree.word,BitVec.ofNat_add,BitVec.add_assoc] using bad
  · intro j hj eq
    have bad := e.injective _ _ (.inl bytex) (wordOwned e (countOK e) _ hj) eq
    exact HeapFree.apartWords e.valid.heap (HeapFree.totalSlots e.valid.heap x hx)
      (countSlot e.valid) (countApart e.valid hx) c.state hi hj bad
  · intro j hj eq
    exact e.disjoint _ bytex ((e.injective _ _ (.inl bytex) (.inr (slotByte e hj)) eq).symm ▸ slotByte e hj)

end Libp2p.ConnFree.RISCV64
