import Proofs.VarintPutRISCV64Replay

namespace Libp2p.VarintPut.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- A sequence of virtual byte writes cannot change a physically disjoint byte. -/
theorem patchBytes_view_outside (p : Placement) (s : Machine) (address query : Address)
    (bytes : List (BitVec 8))
    (apart : ∀ i, i < bytes.length →
      p.physical (address + BitVec.ofNat 64 i) ≠ p.physical query) :
    (p.view (patchBytes p s address bytes)).byteAt query = (p.view s).byteAt query := by
  induction bytes generalizing s address with
  | nil => rfl
  | cons head tail ih =>
    have headApart : p.physical address ≠ p.physical query := by
      simpa using apart 0 (by simp)
    have tailApart : ∀ i, i < tail.length →
        p.physical (address + 1#64 + BitVec.ofNat 64 i) ≠ p.physical query := by
      intro i hi
      have h := apart (i + 1) (by simp; omega)
      rw [BitVec.ofNat_add] at h
      change p.physical (address + (BitVec.ofNat 64 i + 1#64)) ≠ p.physical query at h
      rw [BitVec.add_comm (BitVec.ofNat 64 i) 1#64, ← BitVec.add_assoc] at h
      exact h
    change (p.view (patchBytes p (patchByte s (p.physical address) head) (address + 1#64) tail)).byteAt query = _
    rw [ih _ _ tailApart]
    exact p.view_insert_other s address query head headApart

/-- Every byte in a physically injective output patch has its written value. -/
theorem patchBytes_view_index (p : Placement) (s : Machine) (address : Address)
    (bytes : List (BitVec 8)) (i : Nat) (inside : i < bytes.length)
    (injective : ∀ j k, j < bytes.length → k < bytes.length → j ≠ k →
      p.physical (address + BitVec.ofNat 64 j) ≠ p.physical (address + BitVec.ofNat 64 k)) :
    (p.view (patchBytes p s address bytes)).byteAt (address + BitVec.ofNat 64 i) = bytes[i] := by
  induction bytes generalizing s address i with
  | nil => simp at inside
  | cons head tail ih =>
    cases i with
    | zero =>
      have apart : ∀ j, j < tail.length →
          p.physical (address + 1#64 + BitVec.ofNat 64 j) ≠ p.physical address := by
        intro j hj
        have h := injective (j + 1) 0 (by simp; omega) (by simp) (by omega)
        rw [BitVec.ofNat_add] at h
        simp only [BitVec.add_zero] at h
        change p.physical (address + (BitVec.ofNat 64 j + 1#64)) ≠ p.physical address at h
        rw [BitVec.add_comm (BitVec.ofNat 64 j) 1#64, ← BitVec.add_assoc] at h
        exact h
      simp only [List.getElem_cons_zero, BitVec.add_zero, patchBytes]
      change (p.view (patchBytes p (patchByte s (p.physical address) head) (address + 1#64) tail)).byteAt address = head
      rw [patchBytes_view_outside _ _ _ _ _ apart]
      exact p.view_insert_same s address head
    | succ i =>
      have inTail : i < tail.length := by simpa using inside
      have injTail : ∀ j k, j < tail.length → k < tail.length → j ≠ k →
          p.physical (address + 1#64 + BitVec.ofNat 64 j) ≠ p.physical (address + 1#64 + BitVec.ofNat 64 k) := by
        intro j k hj hk hne
        have h := injective (j + 1) (k + 1) (by simp; omega) (by simp; omega) (by omega)
        simp only [BitVec.ofNat_add] at h
        change p.physical (address + (BitVec.ofNat 64 j + 1#64)) ≠ p.physical (address + (BitVec.ofNat 64 k + 1#64)) at h
        rw [BitVec.add_comm (BitVec.ofNat 64 j) 1#64, BitVec.add_comm (BitVec.ofNat 64 k) 1#64,
          ← BitVec.add_assoc, ← BitVec.add_assoc] at h
        exact h
      have h := ih (patchByte s (p.physical address) head) (address + 1#64) i inTail injTail
      simp only [patchBytes, List.getElem_cons_succ]
      rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 i) 1#64, ← BitVec.add_assoc]
      exact h

/-- A word patch cannot alter a virtual byte outside its eight physical cells. -/
theorem patchWord_view_outside (p : Placement) (s : Machine) (physical value query : Address)
    (apart : ∀ i, i < 8 → physical + BitVec.ofNat 64 i ≠ p.physical query) :
    (p.view (patchWord s physical value)).byteAt query = (p.view s).byteAt query := by
  unfold patchWord
  have go (indices : List Nat) (h : ∀ i ∈ indices, physical + BitVec.ofNat 64 i ≠ p.physical query)
      (state : Machine) :
      (p.view (indices.foldl (fun m i => patchByte m (physical + BitVec.ofNat 64 i)
        ((value >>> (8 * i)).setWidth 8)) state)).byteAt query = (p.view state).byteAt query := by
    induction indices generalizing state with
    | nil => rfl
    | cons head tail ih =>
      simp only [List.foldl_cons]
      rw [ih (by intro i hi; exact h i (by simp [hi]))]
      have neq : (physical + BitVec.ofNat 64 head).toNat ≠ (p.physical query).toNat :=
        fun eq => h head (by simp) (BitVec.eq_of_toNat_eq eq)
      change ((state.mem.insert (physical + BitVec.ofNat 64 head).toNat _)[(p.physical query).toNat]?).getD 0 = _
      rw [Std.ExtHashMap.getElem?_insert]
      simp only [beq_iff_eq, if_neg neq]
      rfl
  apply go
  intro i hi
  exact apart i (List.mem_range.mp hi)

/-- Observe an encoded byte after the terminal length-word store. -/
theorem patchOutput_view_index (p : Placement) (s : Machine) (address out : Address)
    (bytes : List (BitVec 8)) (i : Nat) (inside : i < bytes.length)
    (injective : ∀ j k, j < bytes.length → k < bytes.length → j ≠ k →
      p.physical (address + BitVec.ofNat 64 j) ≠ p.physical (address + BitVec.ofNat 64 k))
    (apart : ∀ j, j < 8 → p.physical out + BitVec.ofNat 64 j ≠
      p.physical (address + BitVec.ofNat 64 i)) :
    (p.view (patchWord (patchBytes p s address bytes) (p.physical out)
      (BitVec.ofNat 64 bytes.length))).byteAt (address + BitVec.ofNat 64 i) = bytes[i] := by
  rw [patchWord_view_outside p _ _ _ _ apart]
  exact patchBytes_view_index p s address bytes i inside injective

theorem actual_trace_virtual_bytes {p : Placement} {s : Machine} {base input out target : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 0))
    (inPtr : s.regs.get? .x10 = some input) (outPtr : s.regs.get? .x11 = some out)
    (link : s.regs.get? .x1 = some target) (readable : ∃ r ∈ inputs, Span r input 8)
    (inAligned : input.toNat % 8 = 0) (first : Span output (out + 8#64) 8)
    (firstAligned : (out + 8#64).toNat % 8 = 0) (second : Span output (out + 16#64) 8)
    (secondAligned : (out + 16#64).toNat % 8 = 0)
    (byteInside : ∀ i, i ≤ 9 → output.Contains (out + 8#64 + BitVec.ofNat 64 i))
    (lengthInside : Span output out 8) (alignedOut : out.toNat % 8 = 0)
    (alignedReturn : Sail.BitVec.access target 0 = 0#1)
    (returnOutside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ target)
    (injective : ∀ j k, j < 10 → k < 10 → j ≠ k →
      p.physical (out + 8#64 + BitVec.ofNat 64 j) ≠ p.physical (out + 8#64 + BitVec.ofNat 64 k))
    (apart : ∀ i, i < 10 → ∀ j, j < 8 → p.physical out + BitVec.ofNat 64 j ≠
      p.physical (out + 8#64 + BitVec.ofNat 64 i)) :
    let value := UInt64.ofBitVec (mappedBytes (p.view s) input 8)
    let bytes := (Libp2p.VarintPut.reference value).map UInt8.toBitVec
    let cleared := patchWord (patchWord s (p.physical (out + 8#64)) 0) (p.physical (out + 16#64)) 0
    ∃ trace final, trace.length ≤ 67 ∧ FirstReturn base target s trace final ∧ Frame p output s final ∧
      final.regs.get? .PC = some target ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord (patchBytes p cleared (out + 8#64) bytes) (p.physical out)
        (BitVec.ofNat 64 bytes.length)).mem ∧
      ∀ i, (inside : i < bytes.length) →
        (p.view final).byteAt (out + 8#64 + BitVec.ofNat 64 i) = bytes[i] := by
  obtain ⟨trace, final, bound, replay, frame, ret, status, mem⟩ :=
    actual_trace_reference boundary valid loaded even pc inPtr outPtr link readable inAligned first firstAligned
      second secondAligned byteInside lengthInside alignedOut alignedReturn returnOutside
  refine ⟨trace, final, bound, replay, frame, ret, status, mem, ?_⟩
  intro i hi
  have boundBytes := Libp2p.VarintPut.reference_length_le (UInt64.ofBitVec (mappedBytes (p.view s) input 8))
  have hi10 : i < 10 := by simpa using (show i < 10 by simp only [List.length_map] at hi; omega)
  have inj : ∀ j k, j < ((Libp2p.VarintPut.reference (UInt64.ofBitVec (mappedBytes (p.view s) input 8))).map UInt8.toBitVec).length →
      k < ((Libp2p.VarintPut.reference (UInt64.ofBitVec (mappedBytes (p.view s) input 8))).map UInt8.toBitVec).length → j ≠ k →
      p.physical (out + 8#64 + BitVec.ofNat 64 j) ≠ p.physical (out + 8#64 + BitVec.ofNat 64 k) := by
    intro j k hj hk hne
    simp only [List.length_map] at hj hk
    exact injective j k (by omega) (by omega) hne
  change (p.view final).byteAt _ = _
  have viewed := patchOutput_view_index p
    (patchWord (patchWord s (p.physical (out + 8#64)) 0) (p.physical (out + 16#64)) 0)
    (out + 8#64) out _ i hi inj (apart i hi10)
  change (p.view final).byteAt _ = _
  unfold Placement.view at viewed ⊢
  simp only at viewed ⊢
  rw [mem]
  exact viewed

private theorem address_offset_injective (base : Address) (i j : Nat)
    (hi : i < 24) (hj : j < 24) (hne : i ≠ j) :
    base + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
  intro eq
  have h := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp eq)
  simp only [BitVec.toNat_ofNat] at h
  have ilt : i < 2 ^ 64 := by omega
  have jlt : j < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt ilt, Nat.mod_eq_of_lt jlt] at h
  exact hne h

theorem Boundary.encoder_bytes_injective {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (inside : ∀ i, i ≤ 9 → output.Contains (out + 8#64 + BitVec.ofNat 64 i)) :
    ∀ j k, j < 10 → k < 10 → j ≠ k →
      p.physical (out + 8#64 + BitVec.ofNat 64 j) ≠ p.physical (out + 8#64 + BitVec.ofNat 64 k) := by
  intro j k hj hk neq equal
  have addr := boundary.distinctOutput _ _ (inside j (by omega)) (inside k (by omega)) equal
  exact address_offset_injective (out + 8#64) j k (by omega) (by omega) neq addr

theorem Boundary.encoder_word_apart {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (inside : ∀ i, i ≤ 9 → output.Contains (out + 8#64 + BitVec.ofNat 64 i))
    (lengthInside : Span output out 8) :
    ∀ i, i < 10 → ∀ j, j < 8 → p.physical out + BitVec.ofNat 64 j ≠
      p.physical (out + 8#64 + BitVec.ofNat 64 i) := by
  intro i hi j hj eq
  rw [← boundary.contiguousWord out lengthInside j hj] at eq
  have addr := boundary.distinctOutput _ _ (lengthInside j hj) (inside i (by omega)) eq
  have apart := address_offset_injective out j (8 + i) (by omega) (by omega) (by omega)
  apply apart
  simpa [BitVec.ofNat_add, BitVec.add_assoc] using addr

theorem actual_virtual_bytes {p : Placement} {s : Machine} {base input out target : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 0))
    (inPtr : s.regs.get? .x10 = some input) (outPtr : s.regs.get? .x11 = some out)
    (link : s.regs.get? .x1 = some target) (readable : ∃ r ∈ inputs, Span r input 8)
    (inAligned : input.toNat % 8 = 0) (first : Span output (out + 8#64) 8)
    (firstAligned : (out + 8#64).toNat % 8 = 0) (second : Span output (out + 16#64) 8)
    (secondAligned : (out + 16#64).toNat % 8 = 0)
    (byteInside : ∀ i, i ≤ 9 → output.Contains (out + 8#64 + BitVec.ofNat 64 i))
    (lengthInside : Span output out 8) (alignedOut : out.toNat % 8 = 0)
    (alignedReturn : Sail.BitVec.access target 0 = 0#1)
    (returnOutside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ target)
 :
    let value := UInt64.ofBitVec (mappedBytes (p.view s) input 8)
    let bytes := (Libp2p.VarintPut.reference value).map UInt8.toBitVec
    let cleared := patchWord (patchWord s (p.physical (out + 8#64)) 0) (p.physical (out + 16#64)) 0
    ∃ trace final, trace.length ≤ 67 ∧ FirstReturn base target s trace final ∧ Frame p output s final ∧
      final.regs.get? .PC = some target ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord (patchBytes p cleared (out + 8#64) bytes) (p.physical out)
        (BitVec.ofNat 64 bytes.length)).mem ∧
      ∀ i, (inside : i < bytes.length) →
        (p.view final).byteAt (out + 8#64 + BitVec.ofNat 64 i) = bytes[i] := by
  exact actual_trace_virtual_bytes boundary valid loaded even pc inPtr outPtr link readable inAligned
    first firstAligned second secondAligned byteInside lengthInside alignedOut alignedReturn returnOutside
    (boundary.encoder_bytes_injective byteInside) (boundary.encoder_word_apart byteInside lengthInside)

set_option maxHeartbeats 1000000 in
/-- Reading each physical cell of a word patch returns the little-endian byte. -/
theorem patchWord_view_index (p : Placement) (s : Machine) (physical value query : Address)
    (i : Nat) (inside : i < 8)
    (maps : p.physical query = physical + BitVec.ofNat 64 i) :
    (p.view (patchWord s physical value)).byteAt query = (value >>> (8 * i)).setWidth 8 := by
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  unfold patchWord
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  rcases choices with h | h | h | h | h | h | h | h <;> subst i <;>
    simp [patchByte, Placement.view, maps, Std.ExtHashMap.getElem?_insert]
  all_goals have hlt := physical.isLt
  all_goals repeat' (split <;> try omega)
  all_goals simp_all

theorem actual_virtual_output {p : Placement} {s : Machine} {base input out target : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 0))
    (inPtr : s.regs.get? .x10 = some input) (outPtr : s.regs.get? .x11 = some out)
    (link : s.regs.get? .x1 = some target) (readable : ∃ r ∈ inputs, Span r input 8)
    (inAligned : input.toNat % 8 = 0) (first : Span output (out + 8#64) 8)
    (firstAligned : (out + 8#64).toNat % 8 = 0) (second : Span output (out + 16#64) 8)
    (secondAligned : (out + 16#64).toNat % 8 = 0)
    (byteInside : ∀ i, i ≤ 9 → output.Contains (out + 8#64 + BitVec.ofNat 64 i))
    (lengthInside : Span output out 8) (alignedOut : out.toNat % 8 = 0)
    (alignedReturn : Sail.BitVec.access target 0 = 0#1)
    (returnOutside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ target)
 :
    let value := UInt64.ofBitVec (mappedBytes (p.view s) input 8)
    let bytes := (Libp2p.VarintPut.reference value).map UInt8.toBitVec
    let cleared := patchWord (patchWord s (p.physical (out + 8#64)) 0) (p.physical (out + 16#64)) 0
    ∃ trace final, trace.length ≤ 67 ∧ FirstReturn base target s trace final ∧ Frame p output s final ∧
      final.regs.get? .PC = some target ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord (patchBytes p cleared (out + 8#64) bytes) (p.physical out)
        (BitVec.ofNat 64 bytes.length)).mem ∧
      (∀ i, (inside : i < bytes.length) →
        (p.view final).byteAt (out + 8#64 + BitVec.ofNat 64 i) = bytes[i]) ∧
      ∀ j, j < 8 → (p.view final).byteAt (out + BitVec.ofNat 64 j) =
        ((BitVec.ofNat 64 bytes.length) >>> (8 * j)).setWidth 8 := by
  obtain ⟨trace, final, bound, replay, frame, ret, status, mem, observed⟩ :=
    actual_virtual_bytes boundary valid loaded even pc inPtr outPtr link readable inAligned
      first firstAligned second secondAligned byteInside lengthInside alignedOut alignedReturn returnOutside
  refine ⟨trace, final, bound, replay, frame, ret, status, mem, observed, ?_⟩
  intro j hj
  have view := patchWord_view_index p
    (patchBytes p (patchWord (patchWord s (p.physical (out + 8#64)) 0)
      (p.physical (out + 16#64)) 0) (out + 8#64)
      ((Libp2p.VarintPut.reference (UInt64.ofBitVec (mappedBytes (p.view s) input 8))).map UInt8.toBitVec))
    (p.physical out) (BitVec.ofNat 64 ((Libp2p.VarintPut.reference
      (UInt64.ofBitVec (mappedBytes (p.view s) input 8))).map UInt8.toBitVec).length)
    (out + BitVec.ofNat 64 j) j hj (boundary.contiguousWord out lengthInside j hj)
  unfold Placement.view at view ⊢
  simp only at view ⊢
  rw [mem]
  exact view

theorem Boundary.encoder_slot_inside {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (_boundary : Boundary p s base inputs output)
    (first : Span output (out + 8#64) 8) (second : Span output (out + 16#64) 8)
    (i : Nat) (hi : i < 16) : output.Contains (out + 8#64 + BitVec.ofNat 64 i) := by
  by_cases small : i < 8
  · exact first i small
  · have h := second (i - 8) (by omega)
    have eq : i = 8 + (i - 8) := by omega
    rw [eq, BitVec.ofNat_add, BitVec.add_assoc]
    rw [← BitVec.add_assoc 8#64 8#64, ← BitVec.add_assoc]
    exact h

theorem Boundary.encoder_physical_apart {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (i j : Nat) (hi : i < 24) (hj : j < 24) (hne : i ≠ j)
    (left : output.Contains (out + BitVec.ofNat 64 i))
    (right : output.Contains (out + BitVec.ofNat 64 j)) :
    p.physical (out + BitVec.ofNat 64 i) ≠ p.physical (out + BitVec.ofNat 64 j) := by
  intro eq
  exact address_offset_injective out i j hi hj hne (boundary.distinctOutput _ _ left right eq)

/-- Both initialized output words read as zero throughout the fixed payload. -/
theorem Boundary.encoder_cleared_zero {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (first : Span output (out + 8#64) 8) (second : Span output (out + 16#64) 8)
    (i : Nat) (hi : i < 16) :
    (p.view (patchWord (patchWord s (p.physical (out + 8#64)) 0)
      (p.physical (out + 16#64)) 0)).byteAt (out + 8#64 + BitVec.ofNat 64 i) = 0 := by
  by_cases small : i < 8
  · have apart : ∀ j, j < 8 → p.physical (out + 16#64) + BitVec.ofNat 64 j ≠
        p.physical (out + 8#64 + BitVec.ofNat 64 i) := by
      intro j hj
      rw [← boundary.contiguousWord (out + 16#64) second j hj]
      have distinct := boundary.encoder_physical_apart (16 + j) (8 + i) (by omega) (by omega) (by omega)
        (by simpa [BitVec.ofNat_add, BitVec.add_assoc] using second j hj)
        (by simpa [BitVec.ofNat_add, BitVec.add_assoc] using first i small)
      simpa [BitVec.ofNat_add, BitVec.add_assoc] using distinct
    rw [patchWord_view_outside p _ _ _ _ apart]
    simpa using patchWord_view_index p s (p.physical (out + 8#64)) 0
      (out + 8#64 + BitVec.ofNat 64 i) i small (boundary.contiguousWord (out + 8#64) first i small)
  · have ih : i - 8 < 8 := by omega
    have eq : out + 8#64 + BitVec.ofNat 64 i = out + 16#64 + BitVec.ofNat 64 (i - 8) := by
      have size : i = 8 + (i - 8) := by omega
      have bv : BitVec.ofNat 64 i = 8#64 + BitVec.ofNat 64 (i - 8) := by
        simpa only [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) size
      have eight : 8#64 + 8#64 = 16#64 := by decide
      rw [bv, BitVec.add_assoc, ← BitVec.add_assoc 8#64 8#64, ← BitVec.add_assoc, eight]
    rw [eq]
    simpa using patchWord_view_index p (patchWord s (p.physical (out + 8#64)) 0)
      (p.physical (out + 16#64)) 0 (out + 16#64 + BitVec.ofNat 64 (i - 8)) (i - 8) ih
      (boundary.contiguousWord (out + 16#64) second (i - 8) ih)

/-- The unwritten suffix remains zero after the encoded bytes and length store. -/
theorem Boundary.encoder_tail_zero {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (first : Span output (out + 8#64) 8) (second : Span output (out + 16#64) 8)
    (lengthInside : Span output out 8) (bytes : List (BitVec 8)) (i : Nat)
    (past : bytes.length ≤ i) (inside : i < 16) :
    (p.view (patchWord (patchBytes p (patchWord (patchWord s (p.physical (out + 8#64)) 0)
      (p.physical (out + 16#64)) 0) (out + 8#64) bytes) (p.physical out)
      (BitVec.ofNat 64 bytes.length))).byteAt (out + 8#64 + BitVec.ofNat 64 i) = 0 := by
  have slot := boundary.encoder_slot_inside first second i inside
  have wordApart : ∀ j, j < 8 → p.physical out + BitVec.ofNat 64 j ≠
      p.physical (out + 8#64 + BitVec.ofNat 64 i) := by
    intro j hj
    rw [← boundary.contiguousWord out lengthInside j hj]
    have neq := boundary.encoder_physical_apart j (8 + i) (by omega) (by omega) (by omega)
      (lengthInside j hj) (by simpa [BitVec.ofNat_add, BitVec.add_assoc] using slot)
    simpa [BitVec.ofNat_add, BitVec.add_assoc] using neq
  rw [patchWord_view_outside p _ _ _ _ wordApart]
  have bytesApart : ∀ j, j < bytes.length →
      p.physical (out + 8#64 + BitVec.ofNat 64 j) ≠ p.physical (out + 8#64 + BitVec.ofNat 64 i) := by
    intro j hj
    have earlier := boundary.encoder_slot_inside first second j (by omega)
    have neq := boundary.encoder_physical_apart (8 + j) (8 + i) (by omega) (by omega) (by omega)
      (by simpa [BitVec.ofNat_add, BitVec.add_assoc] using earlier)
      (by simpa [BitVec.ofNat_add, BitVec.add_assoc] using slot)
    simpa [BitVec.ofNat_add, BitVec.add_assoc] using neq
  rw [patchBytes_view_outside p _ _ _ bytes bytesApart]
  exact boundary.encoder_cleared_zero first second i inside

theorem actual_fixed_output {p : Placement} {s : Machine} {base input out target : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 0))
    (inPtr : s.regs.get? .x10 = some input) (outPtr : s.regs.get? .x11 = some out)
    (link : s.regs.get? .x1 = some target) (readable : ∃ r ∈ inputs, Span r input 8)
    (inAligned : input.toNat % 8 = 0) (first : Span output (out + 8#64) 8)
    (firstAligned : (out + 8#64).toNat % 8 = 0) (second : Span output (out + 16#64) 8)
    (secondAligned : (out + 16#64).toNat % 8 = 0)
    (byteInside : ∀ i, i ≤ 9 → output.Contains (out + 8#64 + BitVec.ofNat 64 i))
    (lengthInside : Span output out 8) (alignedOut : out.toNat % 8 = 0)
    (alignedReturn : Sail.BitVec.access target 0 = 0#1)
    (returnOutside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ target)
 :
    let value := UInt64.ofBitVec (mappedBytes (p.view s) input 8)
    let bytes := (Libp2p.VarintPut.reference value).map UInt8.toBitVec
    let cleared := patchWord (patchWord s (p.physical (out + 8#64)) 0) (p.physical (out + 16#64)) 0
    ∃ trace final, trace.length ≤ 67 ∧ FirstReturn base target s trace final ∧ Frame p output s final ∧
      final.regs.get? .PC = some target ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord (patchBytes p cleared (out + 8#64) bytes) (p.physical out)
        (BitVec.ofNat 64 bytes.length)).mem ∧
      (∀ i, (inside : i < bytes.length) →
        (p.view final).byteAt (out + 8#64 + BitVec.ofNat 64 i) = bytes[i]) ∧
      (∀ j, j < 8 → (p.view final).byteAt (out + BitVec.ofNat 64 j) =
        ((BitVec.ofNat 64 bytes.length) >>> (8 * j)).setWidth 8) ∧
      ∀ i, bytes.length ≤ i → i < 16 →
        (p.view final).byteAt (out + 8#64 + BitVec.ofNat 64 i) = 0 := by
  obtain ⟨trace, final, bound, replay, frame, ret, status, mem, observed, length⟩ :=
    actual_virtual_output boundary valid loaded even pc inPtr outPtr link readable inAligned
      first firstAligned second secondAligned byteInside lengthInside alignedOut alignedReturn returnOutside
  refine ⟨trace, final, bound, replay, frame, ret, status, mem, observed, length, ?_⟩
  intro i past inside
  have tail := boundary.encoder_tail_zero first second lengthInside
    ((Libp2p.VarintPut.reference (UInt64.ofBitVec (mappedBytes (p.view s) input 8))).map UInt8.toBitVec)
    i past inside
  unfold Placement.view at tail ⊢
  simp only at tail ⊢
  rw [mem]
  exact tail

end Libp2p.VarintPut.RISCV64
