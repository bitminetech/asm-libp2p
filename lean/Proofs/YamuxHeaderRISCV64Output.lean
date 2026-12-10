import Proofs.YamuxHeaderRISCV64Call

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Libp2p.YamuxHeader.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem output_addresses_distinct {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (inside : ∀ i, i < 12 → output.Contains (out + BitVec.ofNat 64 i))
    {i j : Nat} (hi : i < 12) (hj : j < 12) (different : i ≠ j) :
    (p.physical (out + BitVec.ofNat 64 i)).toNat ≠
      (p.physical (out + BitVec.ofNat 64 j)).toNat := by
  intro same
  have addr := boundary.distinctOutput _ _ (inside i hi) (inside j hj) (BitVec.eq_of_toNat_eq same)
  have offsets := (BitVec.add_right_inj out).mp addr
  have nats := congrArg BitVec.toNat offsets
  simp only [BitVec.toNat_ofNat] at nats
  have bi : i < 2^64 := by omega
  have bj : j < 2^64 := by omega
  rw [Nat.mod_eq_of_lt bi, Nat.mod_eq_of_lt bj] at nats
  exact different nats

theorem outputMemory_byte_0 {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (inside : ∀ i, i < 12 → output.Contains (out + BitVec.ofNat 64 i))
    (before : Machine) (v5 v6 v7 v28 : BitVec 64) :
    (outputMemory p before out v5 v6 v7 v28)[(p.physical (out + 0#64)).toNat]? =
      some (expectedBytes v5 v6 v7 v28)[0]! := by
  have d1 := output_addresses_distinct boundary inside (i := 1) (j := 0) (by decide) (by decide) (by decide)
  have d2 := output_addresses_distinct boundary inside (i := 2) (j := 0) (by decide) (by decide) (by decide)
  have d3 := output_addresses_distinct boundary inside (i := 3) (j := 0) (by decide) (by decide) (by decide)
  have d4 := output_addresses_distinct boundary inside (i := 4) (j := 0) (by decide) (by decide) (by decide)
  have d5 := output_addresses_distinct boundary inside (i := 5) (j := 0) (by decide) (by decide) (by decide)
  have d6 := output_addresses_distinct boundary inside (i := 6) (j := 0) (by decide) (by decide) (by decide)
  have d7 := output_addresses_distinct boundary inside (i := 7) (j := 0) (by decide) (by decide) (by decide)
  have d8 := output_addresses_distinct boundary inside (i := 8) (j := 0) (by decide) (by decide) (by decide)
  have d9 := output_addresses_distinct boundary inside (i := 9) (j := 0) (by decide) (by decide) (by decide)
  have d10 := output_addresses_distinct boundary inside (i := 10) (j := 0) (by decide) (by decide) (by decide)
  have d11 := output_addresses_distinct boundary inside (i := 11) (j := 0) (by decide) (by decide) (by decide)
  simp only [outputMemory, Std.ExtHashMap.getElem?_insert]
  simp only [BitVec.add_zero] at *
  simp [expectedBytes, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11]

theorem outputMemory_byte_1 {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (inside : ∀ i, i < 12 → output.Contains (out + BitVec.ofNat 64 i))
    (before : Machine) (v5 v6 v7 v28 : BitVec 64) :
    (outputMemory p before out v5 v6 v7 v28)[(p.physical (out + 1#64)).toNat]? =
      some (expectedBytes v5 v6 v7 v28)[1]! := by
  have d2 := output_addresses_distinct boundary inside (i := 2) (j := 1) (by decide) (by decide) (by decide)
  have d3 := output_addresses_distinct boundary inside (i := 3) (j := 1) (by decide) (by decide) (by decide)
  have d4 := output_addresses_distinct boundary inside (i := 4) (j := 1) (by decide) (by decide) (by decide)
  have d5 := output_addresses_distinct boundary inside (i := 5) (j := 1) (by decide) (by decide) (by decide)
  have d6 := output_addresses_distinct boundary inside (i := 6) (j := 1) (by decide) (by decide) (by decide)
  have d7 := output_addresses_distinct boundary inside (i := 7) (j := 1) (by decide) (by decide) (by decide)
  have d8 := output_addresses_distinct boundary inside (i := 8) (j := 1) (by decide) (by decide) (by decide)
  have d9 := output_addresses_distinct boundary inside (i := 9) (j := 1) (by decide) (by decide) (by decide)
  have d10 := output_addresses_distinct boundary inside (i := 10) (j := 1) (by decide) (by decide) (by decide)
  have d11 := output_addresses_distinct boundary inside (i := 11) (j := 1) (by decide) (by decide) (by decide)
  simp only [outputMemory, Std.ExtHashMap.getElem?_insert]
  simp [expectedBytes, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11]

theorem outputMemory_byte_2 {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (inside : ∀ i, i < 12 → output.Contains (out + BitVec.ofNat 64 i))
    (before : Machine) (v5 v6 v7 v28 : BitVec 64) :
    (outputMemory p before out v5 v6 v7 v28)[(p.physical (out + 2#64)).toNat]? =
      some (expectedBytes v5 v6 v7 v28)[2]! := by
  have d3 := output_addresses_distinct boundary inside (i := 3) (j := 2) (by decide) (by decide) (by decide)
  have d4 := output_addresses_distinct boundary inside (i := 4) (j := 2) (by decide) (by decide) (by decide)
  have d5 := output_addresses_distinct boundary inside (i := 5) (j := 2) (by decide) (by decide) (by decide)
  have d6 := output_addresses_distinct boundary inside (i := 6) (j := 2) (by decide) (by decide) (by decide)
  have d7 := output_addresses_distinct boundary inside (i := 7) (j := 2) (by decide) (by decide) (by decide)
  have d8 := output_addresses_distinct boundary inside (i := 8) (j := 2) (by decide) (by decide) (by decide)
  have d9 := output_addresses_distinct boundary inside (i := 9) (j := 2) (by decide) (by decide) (by decide)
  have d10 := output_addresses_distinct boundary inside (i := 10) (j := 2) (by decide) (by decide) (by decide)
  have d11 := output_addresses_distinct boundary inside (i := 11) (j := 2) (by decide) (by decide) (by decide)
  simp only [outputMemory, Std.ExtHashMap.getElem?_insert]
  simp [expectedBytes, d3, d4, d5, d6, d7, d8, d9, d10, d11]

theorem outputMemory_byte_3 {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (inside : ∀ i, i < 12 → output.Contains (out + BitVec.ofNat 64 i))
    (before : Machine) (v5 v6 v7 v28 : BitVec 64) :
    (outputMemory p before out v5 v6 v7 v28)[(p.physical (out + 3#64)).toNat]? =
      some (expectedBytes v5 v6 v7 v28)[3]! := by
  have d4 := output_addresses_distinct boundary inside (i := 4) (j := 3) (by decide) (by decide) (by decide)
  have d5 := output_addresses_distinct boundary inside (i := 5) (j := 3) (by decide) (by decide) (by decide)
  have d6 := output_addresses_distinct boundary inside (i := 6) (j := 3) (by decide) (by decide) (by decide)
  have d7 := output_addresses_distinct boundary inside (i := 7) (j := 3) (by decide) (by decide) (by decide)
  have d8 := output_addresses_distinct boundary inside (i := 8) (j := 3) (by decide) (by decide) (by decide)
  have d9 := output_addresses_distinct boundary inside (i := 9) (j := 3) (by decide) (by decide) (by decide)
  have d10 := output_addresses_distinct boundary inside (i := 10) (j := 3) (by decide) (by decide) (by decide)
  have d11 := output_addresses_distinct boundary inside (i := 11) (j := 3) (by decide) (by decide) (by decide)
  simp only [outputMemory, Std.ExtHashMap.getElem?_insert]
  simp [expectedBytes, d4, d5, d6, d7, d8, d9, d10, d11]

theorem outputMemory_byte_4 {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (inside : ∀ i, i < 12 → output.Contains (out + BitVec.ofNat 64 i))
    (before : Machine) (v5 v6 v7 v28 : BitVec 64) :
    (outputMemory p before out v5 v6 v7 v28)[(p.physical (out + 4#64)).toNat]? =
      some (expectedBytes v5 v6 v7 v28)[4]! := by
  have d5 := output_addresses_distinct boundary inside (i := 5) (j := 4) (by decide) (by decide) (by decide)
  have d6 := output_addresses_distinct boundary inside (i := 6) (j := 4) (by decide) (by decide) (by decide)
  have d7 := output_addresses_distinct boundary inside (i := 7) (j := 4) (by decide) (by decide) (by decide)
  have d8 := output_addresses_distinct boundary inside (i := 8) (j := 4) (by decide) (by decide) (by decide)
  have d9 := output_addresses_distinct boundary inside (i := 9) (j := 4) (by decide) (by decide) (by decide)
  have d10 := output_addresses_distinct boundary inside (i := 10) (j := 4) (by decide) (by decide) (by decide)
  have d11 := output_addresses_distinct boundary inside (i := 11) (j := 4) (by decide) (by decide) (by decide)
  simp only [outputMemory, Std.ExtHashMap.getElem?_insert]
  simp [expectedBytes, d5, d6, d7, d8, d9, d10, d11]

theorem outputMemory_byte_5 {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (inside : ∀ i, i < 12 → output.Contains (out + BitVec.ofNat 64 i))
    (before : Machine) (v5 v6 v7 v28 : BitVec 64) :
    (outputMemory p before out v5 v6 v7 v28)[(p.physical (out + 5#64)).toNat]? =
      some (expectedBytes v5 v6 v7 v28)[5]! := by
  have d6 := output_addresses_distinct boundary inside (i := 6) (j := 5) (by decide) (by decide) (by decide)
  have d7 := output_addresses_distinct boundary inside (i := 7) (j := 5) (by decide) (by decide) (by decide)
  have d8 := output_addresses_distinct boundary inside (i := 8) (j := 5) (by decide) (by decide) (by decide)
  have d9 := output_addresses_distinct boundary inside (i := 9) (j := 5) (by decide) (by decide) (by decide)
  have d10 := output_addresses_distinct boundary inside (i := 10) (j := 5) (by decide) (by decide) (by decide)
  have d11 := output_addresses_distinct boundary inside (i := 11) (j := 5) (by decide) (by decide) (by decide)
  simp only [outputMemory, Std.ExtHashMap.getElem?_insert]
  simp [expectedBytes, d6, d7, d8, d9, d10, d11]

theorem outputMemory_byte_6 {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (inside : ∀ i, i < 12 → output.Contains (out + BitVec.ofNat 64 i))
    (before : Machine) (v5 v6 v7 v28 : BitVec 64) :
    (outputMemory p before out v5 v6 v7 v28)[(p.physical (out + 6#64)).toNat]? =
      some (expectedBytes v5 v6 v7 v28)[6]! := by
  have d7 := output_addresses_distinct boundary inside (i := 7) (j := 6) (by decide) (by decide) (by decide)
  have d8 := output_addresses_distinct boundary inside (i := 8) (j := 6) (by decide) (by decide) (by decide)
  have d9 := output_addresses_distinct boundary inside (i := 9) (j := 6) (by decide) (by decide) (by decide)
  have d10 := output_addresses_distinct boundary inside (i := 10) (j := 6) (by decide) (by decide) (by decide)
  have d11 := output_addresses_distinct boundary inside (i := 11) (j := 6) (by decide) (by decide) (by decide)
  simp only [outputMemory, Std.ExtHashMap.getElem?_insert]
  simp [expectedBytes, d7, d8, d9, d10, d11]

theorem outputMemory_byte_7 {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (inside : ∀ i, i < 12 → output.Contains (out + BitVec.ofNat 64 i))
    (before : Machine) (v5 v6 v7 v28 : BitVec 64) :
    (outputMemory p before out v5 v6 v7 v28)[(p.physical (out + 7#64)).toNat]? =
      some (expectedBytes v5 v6 v7 v28)[7]! := by
  have d8 := output_addresses_distinct boundary inside (i := 8) (j := 7) (by decide) (by decide) (by decide)
  have d9 := output_addresses_distinct boundary inside (i := 9) (j := 7) (by decide) (by decide) (by decide)
  have d10 := output_addresses_distinct boundary inside (i := 10) (j := 7) (by decide) (by decide) (by decide)
  have d11 := output_addresses_distinct boundary inside (i := 11) (j := 7) (by decide) (by decide) (by decide)
  simp only [outputMemory, Std.ExtHashMap.getElem?_insert]
  simp [expectedBytes, d8, d9, d10, d11]

theorem outputMemory_byte_8 {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (inside : ∀ i, i < 12 → output.Contains (out + BitVec.ofNat 64 i))
    (before : Machine) (v5 v6 v7 v28 : BitVec 64) :
    (outputMemory p before out v5 v6 v7 v28)[(p.physical (out + 8#64)).toNat]? =
      some (expectedBytes v5 v6 v7 v28)[8]! := by
  have d9 := output_addresses_distinct boundary inside (i := 9) (j := 8) (by decide) (by decide) (by decide)
  have d10 := output_addresses_distinct boundary inside (i := 10) (j := 8) (by decide) (by decide) (by decide)
  have d11 := output_addresses_distinct boundary inside (i := 11) (j := 8) (by decide) (by decide) (by decide)
  simp only [outputMemory, Std.ExtHashMap.getElem?_insert]
  simp [expectedBytes, d9, d10, d11]

theorem outputMemory_byte_9 {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (inside : ∀ i, i < 12 → output.Contains (out + BitVec.ofNat 64 i))
    (before : Machine) (v5 v6 v7 v28 : BitVec 64) :
    (outputMemory p before out v5 v6 v7 v28)[(p.physical (out + 9#64)).toNat]? =
      some (expectedBytes v5 v6 v7 v28)[9]! := by
  have d10 := output_addresses_distinct boundary inside (i := 10) (j := 9) (by decide) (by decide) (by decide)
  have d11 := output_addresses_distinct boundary inside (i := 11) (j := 9) (by decide) (by decide) (by decide)
  simp only [outputMemory, Std.ExtHashMap.getElem?_insert]
  simp [expectedBytes, d10, d11]

theorem outputMemory_byte_10 {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (inside : ∀ i, i < 12 → output.Contains (out + BitVec.ofNat 64 i))
    (before : Machine) (v5 v6 v7 v28 : BitVec 64) :
    (outputMemory p before out v5 v6 v7 v28)[(p.physical (out + 10#64)).toNat]? =
      some (expectedBytes v5 v6 v7 v28)[10]! := by
  have d11 := output_addresses_distinct boundary inside (i := 11) (j := 10) (by decide) (by decide) (by decide)
  simp only [outputMemory, Std.ExtHashMap.getElem?_insert]
  simp [expectedBytes, d11]

theorem outputMemory_byte_11 {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (inside : ∀ i, i < 12 → output.Contains (out + BitVec.ofNat 64 i))
    (before : Machine) (v5 v6 v7 v28 : BitVec 64) :
    (outputMemory p before out v5 v6 v7 v28)[(p.physical (out + 11#64)).toNat]? =
      some (expectedBytes v5 v6 v7 v28)[11]! := by
  simp only [outputMemory, Std.ExtHashMap.getElem?_insert]
  simp [expectedBytes]

theorem outputMemory_bytes {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (inside : ∀ i, i < 12 → output.Contains (out + BitVec.ofNat 64 i))
    (before : Machine) (v5 v6 v7 v28 : BitVec 64) (i : Nat) (bound : i < 12) :
    (outputMemory p before out v5 v6 v7 v28)[(p.physical (out + BitVec.ofNat 64 i)).toNat]? =
      some (expectedBytes v5 v6 v7 v28)[i]! := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact outputMemory_byte_0 boundary inside before v5 v6 v7 v28
  · exact outputMemory_byte_1 boundary inside before v5 v6 v7 v28
  · exact outputMemory_byte_2 boundary inside before v5 v6 v7 v28
  · exact outputMemory_byte_3 boundary inside before v5 v6 v7 v28
  · exact outputMemory_byte_4 boundary inside before v5 v6 v7 v28
  · exact outputMemory_byte_5 boundary inside before v5 v6 v7 v28
  · exact outputMemory_byte_6 boundary inside before v5 v6 v7 v28
  · exact outputMemory_byte_7 boundary inside before v5 v6 v7 v28
  · exact outputMemory_byte_8 boundary inside before v5 v6 v7 v28
  · exact outputMemory_byte_9 boundary inside before v5 v6 v7 v28
  · exact outputMemory_byte_10 boundary inside before v5 v6 v7 v28
  · exact outputMemory_byte_11 boundary inside before v5 v6 v7 v28

/-- Every fetched instruction retires and the observed output agrees with
    the pinned EthLib adapter for all four 64-bit input words. -/
theorem invocation_refines {p : Placement} {s : Machine} {base out target : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : s.regs.get? .PC = some (sitePC base 0))
    (a b c d : Address)
    (pa : s.regs.get? .x10 = some a) (pb : s.regs.get? .x11 = some b)
    (pc' : s.regs.get? .x12 = some c) (pd : s.regs.get? .x13 = some d)
    (outReg : s.regs.get? .x14 = some out) (linkReg : s.regs.get? .x1 = some target)
    (linkAligned : Sail.BitVec.access target 0 = 0#1)
    (aa : a.toNat % 8 = 0) (ab : b.toNat % 8 = 0)
    (ac : c.toNat % 8 = 0) (ad : d.toNat % 8 = 0)
    (la : ∃ r ∈ inputs, Span r a 8) (lb : ∃ r ∈ inputs, Span r b 8)
    (lc : ∃ r ∈ inputs, Span r c 8) (ld : ∃ r ∈ inputs, Span r d 8)
    (inside : ∀ i, i < 12 → output.Contains (out + BitVec.ofNat 64 i)) :
    ∃ u, Replay base s sites u ∧ Frame p output s u ∧
      u.regs.get? .PC = some target ∧ u.regs.get? .x10 = some 0#64 ∧
      ∀ i, i < 12 → (p.view u).byteAt (out + BitVec.ofNat 64 i) =
        ((fromWords (UInt64.ofBitVec (mappedBytes (p.view s) a 8))
          (UInt64.ofBitVec (mappedBytes (p.view s) b 8))
          (UInt64.ofBitVec (mappedBytes (p.view s) c 8))
          (UInt64.ofBitVec (mappedBytes (p.view s) d 8))).map UInt8.toBitVec)[i]! := by
  obtain ⟨t, loads, frame, r5, r6, r7, r28, pc4, _⟩ :=
    load_inputs boundary valid loaded even pc a b c d pa pb pc' pd aa ab ac ad la lb lc ld
  obtain ⟨u, body, finalFrame, finalPC, status, outputMem⟩ := body_from_loaded boundary frame
    valid loaded even pc4 outReg linkReg linkAligned _ _ _ _ r5 r6 r7 r28 inside
  refine ⟨u, ?_, finalFrame, finalPC, status, ?_⟩
  · change Replay base s ([siteAt 0, siteAt 1, siteAt 2, siteAt 3] ++
      [siteAt 4, siteAt 5, siteAt 6, siteAt 7, siteAt 8, siteAt 9, siteAt 10,
       siteAt 11, siteAt 12, siteAt 13, siteAt 14, siteAt 15, siteAt 16, siteAt 17,
       siteAt 18, siteAt 19, siteAt 20, siteAt 21, siteAt 22, siteAt 23, siteAt 24]) u
    exact loads.trans body
  · intro i bound
    have byte := outputMemory_bytes boundary inside t (mappedBytes (p.view s) a 8)
      (mappedBytes (p.view s) b 8) (mappedBytes (p.view s) c 8) (mappedBytes (p.view s) d 8) i bound
    rw [← outputMem] at byte
    change (u.mem[(p.physical (out + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
    rw [byte, expectedBytes_eq_reference]
    rfl

end Libp2p.YamuxHeader.RISCV64
