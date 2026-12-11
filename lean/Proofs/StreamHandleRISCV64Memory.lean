import Proofs.StreamHandleRISCV64Boundary
import Proofs.StreamHandleReference

noncomputable section

namespace Libp2p.StreamHandle.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open MplexHeader.RISCV64 (mapped_saved_word mapped_outside_word mapped_equal Outside physicalApart)
open VarintLength.RISCV64 (address_offset region_contains_offset patchWord)

variable [placement : Placement]

abbrev Slot := Fin 4

def Call.slot (c : Call) (i : Slot) : Address := c.descriptor + BitVec.ofNat 64 (8 * i.val)

omit placement in
theorem Call.slotWord (c : Call) (i : Slot) : c.frameWord (c.slot i) := by
  have cases : ∀ i : Slot, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide +kernel
  rcases cases i with rfl | rfl | rfl | rfl
  · exact .inl (BitVec.add_zero _)
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))

omit placement in
theorem Call.slotAligned (c : Call) (aligned : c.stack.toNat % 16 = 0) (i : Slot) :
    (c.slot i).toNat % 8 = 0 :=
  aligned_offset c.descriptor (8 * i.val) (frame_aligned aligned) (by omega)

theorem Boundary.slotsApart {c : Call} {p : Mapping} {s : Machine}
    (b : Boundary c p s) {i j : Slot} (apart : i ≠ j) :
    ∀ x < 8, ∀ y < 8, p.physical (c.slot i + BitVec.ofNat 64 x) ≠ p.physical (c.slot j) + BitVec.ofNat 64 y := by
  intro x hx y hy eq
  have lx := b.frameSpan (c.slotWord i) x hx
  have ly := b.frameSpan (c.slotWord j) y hy
  rw [← b.contiguous (c.slot j) (.inl (c.slotWord j)) y hy] at eq
  apply (b.frameInjective _ _ lx ly ?_) eq
  intro same
  change c.descriptor + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 x =
    c.descriptor + BitVec.ofNat 64 (8 * j.val) + BitVec.ofNat 64 y at same
  rw [address_offset, address_offset, BitVec.add_right_inj] at same
  have nat := congrArg BitVec.toNat same
  have left : 8 * i.val + x < 2^64 := by have := i.isLt; omega
  have right : 8 * j.val + y < 2^64 := by have := j.isLt; omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt left, Nat.mod_eq_of_lt right] at nat
  exact apart (Fin.ext (by omega))

theorem Boundary.storedSlot {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (i : Slot) (site : Fin 16) (word : Address) :
    mappedBytes (p.view (storeAdvanced p c.base site t (c.slot i) word)) (c.slot i) 8 = word :=
  mapped_saved_word p t (c.slot i) word (b.contiguous _ (.inl (c.slotWord i)))

theorem Boundary.otherSlot {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) {i j : Slot} (apart : i ≠ j) (site : Fin 16) (word : Address) :
    mappedBytes (p.view (storeAdvanced p c.base site t (c.slot j) word)) (c.slot i) 8 =
      mappedBytes (p.view t) (c.slot i) 8 :=
  mapped_outside_word p t _ _ _ (b.slotsApart apart)

theorem Boundary.storeOutside {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (reg : Region) (apart : physicalApart p c.frame reg)
    {address : Address} (span : Span reg address 8) {write : Address} (word : c.frameWord write)
    (site : Fin 16) (value : Address) :
    mappedBytes (p.view (storeAdvanced p c.base site t write value)) address 8 =
      mappedBytes (p.view t) address 8 := by
  apply mapped_outside_word
  intro i hi j hj eq
  apply apart _ (b.frameSpan word j hj) _ (span i hi)
  rw [b.contiguous write (.inl word) j hj]
  exact eq.symm

theorem Boundary.frameWrite {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) {address : Address} (inside : c.frameWord address) (site : Fin 16) (value : Address) :
    Outside p t (storeAdvanced p c.base site t address value) [c.frame, c.out] := by
  have old := VarintPut.RISCV64.Frame.refl p c.frame t
  have patched := old.patchWord address value (b.frameSpan inside) (b.contiguous address (.inl inside))
    (fun j hj => (b.contiguous address (.inl inside) j hj).symm ▸ b.ordinary address (.inl inside) j hj)
  intro physical disjoint
  exact patched.outside physical (disjoint c.frame (by simp))

theorem Boundary.argumentSpan {c : Call} {p : Mapping} {s : Machine} (b : Boundary c p s) :
    Span c.arg c.input 8 := fun i bound => region_contains_offset _ b.argValid i bound

theorem Boundary.outputSpan {c : Call} {p : Mapping} {s : Machine} (b : Boundary c p s) :
    Span c.out c.output 8 := fun i bound => region_contains_offset _ b.outValid i bound

theorem Boundary.tableSpan {c : Call} {p : Mapping} {s : Machine} (b : Boundary c p s) :
    Span c.state (c.node + 1312#64) 8 := by
  have start := c.pick.valid.fixed
  have extent := c.pick.valid.fits
  intro i hi
  change c.state.Contains (c.node + BitVec.ofNat 64 1312 + BitVec.ofNat 64 i)
  rw [address_offset]
  exact region_contains_offset _ b.stateValid _ (by change 1312 + i < c.extent; omega)

theorem Boundary.generationSpan {c : Call} {p : Mapping} {s : Machine} (b : Boundary c p s) :
    Span c.state (c.node + inputOffset c.pick) 8 := by
  have fit := (Libp2p.Slot.record_range c.pick.table c.pick.valid c.pick.inside).2.2.1
  intro i hi
  change c.state.Contains
    (c.node + BitVec.ofNat 64 (Libp2p.Slot.recordOffset c.pick.table c.pick.index) + BitVec.ofNat 64 i)
  rw [address_offset]
  exact region_contains_offset _ b.stateValid _ (by change _ < c.extent; omega)

omit placement in
theorem protectedWord {c : Call} {p : Mapping} {s t : Machine}
    {reg : Region} {a : Address} (inside : Span reg a 8)
    (fromFrame : physicalApart p c.frame reg) (fromOutput : physicalApart p c.out reg)
    (unchanged : Outside p s t [c.frame, c.out]) :
    mappedBytes (p.view t) a 8 = mappedBytes (p.view s) a 8 := by
  apply unchanged.word_agree
  intro i hi loan member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rintro ⟨v, belongs, hit⟩
  rcases member with rfl | rfl
  · exact fromFrame v belongs _ (inside i hi) hit
  · exact fromOutput v belongs _ (inside i hi) hit

end Libp2p.StreamHandle.RISCV64
