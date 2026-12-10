import Proofs.YamuxHeaderRISCV64Output
import Proofs.VarintLengthRISCV64Concurrency

namespace Libp2p.YamuxHeader.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- Reuse the shared physical RAM byte-commutation theorem. -/
theorem patchByte_commute (s : Machine) (a b : Address) (x y : BitVec 8) (apart : a ≠ b) :
    patchByte (patchByte s a x) b y = patchByte (patchByte s b y) a x := by
  simpa only [patchByte, Libp2p.VarintLength.RISCV64.patchByte] using
    Libp2p.VarintLength.RISCV64.patchByte_commute s a b x y apart

theorem view_patch_peer (p : Placement) (s : Machine) (peer address : Address) (byte : BitVec 8)
    (apart : p.physical address ≠ peer) :
    (p.view (patchByte s peer byte)).byteAt address = (p.view s).byteAt address := by
  simpa only [patchByte, Libp2p.VarintLength.RISCV64.patchByte] using
    Libp2p.VarintLength.RISCV64.view_patch_peer p s peer address byte apart

theorem mappedBytes_patch_peer (p : Placement) (s : Machine) (peer address : Address) (byte : BitVec 8)
    (n : Nat) (apart : ∀ i < n, p.physical (address + BitVec.ofNat 64 i) ≠ peer) :
    mappedBytes (p.view (patchByte s peer byte)) address n = mappedBytes (p.view s) address n := by
  simpa only [patchByte, Libp2p.VarintLength.RISCV64.patchByte] using
    Libp2p.VarintLength.RISCV64.mappedBytes_patch_peer p s peer address byte n apart

theorem Stable.trans {p : Placement} {s t u : Machine}
    (st : Stable p s t) (tu : Stable p t u) : Stable p s u :=
  ⟨st.1.trans tu.1, st.2.trans tu.2⟩

theorem Boundary.rebase {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (stable : Stable p s t) : Boundary p t base inputs output where
  profile u h := boundary.profile u (stable.trans h)
  fetch u h := boundary.fetch u (stable.trans h)
  read u h := boundary.read u (stable.trans h)
  readUnmasked u h := boundary.readUnmasked u (stable.trans h)
  dataProfile u h := boundary.dataProfile u (stable.trans h)
  write u h := boundary.write u (stable.trans h)
  ordinaryOutput := boundary.ordinaryOutput
  separateCode := boundary.separateCode
  distinctOutput := boundary.distinctOutput

theorem peer_stable (p : Placement) (s : Machine) (peer : Address) (byte : BitVec 8)
    (ordinary : p.ordinary peer) : Stable p s (patchByte s peer byte) :=
  ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩

theorem image_peer (p : Placement) (s : Machine) (base peer : Address) (byte : BitVec 8)
    (loaded : ImageMapped (p.view s) base)
    (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer) :
    ImageMapped (p.view (patchByte s peer byte)) base := by
  intro i hi
  rw [view_patch_peer p s peer _ byte (separate i hi)]
  exact loaded i hi

theorem put_patch_commute (s : Machine) (peer : Address) (byte : BitVec 8)
    (r : Register) (v : RegisterType r) :
    put (patchByte s peer byte) r v = patchByte (put s r v) peer byte := rfl

theorem prepared_patch_commute (base : Address) (site : Fin 25) (s : Machine)
    (peer : Address) (byte : BitVec 8) :
    prepared base site (patchByte s peer byte) = patchByte (prepared base site s) peer byte := by
  simp only [prepared, put_patch_commute]

theorem writeAdvanced_patch_commute (base : Address) (site : Fin 25) (s : Machine)
    (peer : Address) (byte : BitVec 8) (r : Register) (v : RegisterType r) :
    writeAdvanced base site (patchByte s peer byte) r v =
      patchByte (writeAdvanced base site s r v) peer byte := by
  simp only [writeAdvanced, prepared_patch_commute, put_patch_commute]

theorem shift_6_peer {p : Placement} {s : Machine} {base peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 6)) (known : s.regs.get? .x6 = some value) :
    Replay base (patchByte s peer byte) [siteAt 6]
      (patchByte (writeAdvanced base 6 s .x29 (value >>> 8)) peer byte) := by
  have stable := peer_stable p s peer byte ordinary
  have image := image_peer p s base peer byte loaded separate
  have result := (Frame.refl p output (patchByte s peer byte)).shift_6 (boundary.rebase stable)
    valid image even value (by simpa [patchByte] using pc) (by simpa [patchByte] using known)
  simpa only [writeAdvanced_patch_commute] using result.1

theorem shift_9_peer {p : Placement} {s : Machine} {base peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 9)) (known : s.regs.get? .x7 = some value) :
    Replay base (patchByte s peer byte) [siteAt 9]
      (patchByte (writeAdvanced base 9 s .x29 (value >>> 24)) peer byte) := by
  have stable := peer_stable p s peer byte ordinary
  have image := image_peer p s base peer byte loaded separate
  have result := (Frame.refl p output (patchByte s peer byte)).shift_9 (boundary.rebase stable)
    valid image even value (by simpa [patchByte] using pc) (by simpa [patchByte] using known)
  simpa only [writeAdvanced_patch_commute] using result.1

theorem shift_11_peer {p : Placement} {s : Machine} {base peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 11)) (known : s.regs.get? .x7 = some value) :
    Replay base (patchByte s peer byte) [siteAt 11]
      (patchByte (writeAdvanced base 11 s .x29 (value >>> 16)) peer byte) := by
  have stable := peer_stable p s peer byte ordinary
  have image := image_peer p s base peer byte loaded separate
  have result := (Frame.refl p output (patchByte s peer byte)).shift_11 (boundary.rebase stable)
    valid image even value (by simpa [patchByte] using pc) (by simpa [patchByte] using known)
  simpa only [writeAdvanced_patch_commute] using result.1

theorem shift_13_peer {p : Placement} {s : Machine} {base peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 13)) (known : s.regs.get? .x7 = some value) :
    Replay base (patchByte s peer byte) [siteAt 13]
      (patchByte (writeAdvanced base 13 s .x29 (value >>> 8)) peer byte) := by
  have stable := peer_stable p s peer byte ordinary
  have image := image_peer p s base peer byte loaded separate
  have result := (Frame.refl p output (patchByte s peer byte)).shift_13 (boundary.rebase stable)
    valid image even value (by simpa [patchByte] using pc) (by simpa [patchByte] using known)
  simpa only [writeAdvanced_patch_commute] using result.1

theorem shift_16_peer {p : Placement} {s : Machine} {base peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 16)) (known : s.regs.get? .x28 = some value) :
    Replay base (patchByte s peer byte) [siteAt 16]
      (patchByte (writeAdvanced base 16 s .x29 (value >>> 24)) peer byte) := by
  have stable := peer_stable p s peer byte ordinary
  have image := image_peer p s base peer byte loaded separate
  have result := (Frame.refl p output (patchByte s peer byte)).shift_16 (boundary.rebase stable)
    valid image even value (by simpa [patchByte] using pc) (by simpa [patchByte] using known)
  simpa only [writeAdvanced_patch_commute] using result.1

theorem shift_18_peer {p : Placement} {s : Machine} {base peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 18)) (known : s.regs.get? .x28 = some value) :
    Replay base (patchByte s peer byte) [siteAt 18]
      (patchByte (writeAdvanced base 18 s .x29 (value >>> 16)) peer byte) := by
  have stable := peer_stable p s peer byte ordinary
  have image := image_peer p s base peer byte loaded separate
  have result := (Frame.refl p output (patchByte s peer byte)).shift_18 (boundary.rebase stable)
    valid image even value (by simpa [patchByte] using pc) (by simpa [patchByte] using known)
  simpa only [writeAdvanced_patch_commute] using result.1

theorem shift_20_peer {p : Placement} {s : Machine} {base peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 20)) (known : s.regs.get? .x28 = some value) :
    Replay base (patchByte s peer byte) [siteAt 20]
      (patchByte (writeAdvanced base 20 s .x29 (value >>> 8)) peer byte) := by
  have stable := peer_stable p s peer byte ordinary
  have image := image_peer p s base peer byte loaded separate
  have result := (Frame.refl p output (patchByte s peer byte)).shift_20 (boundary.rebase stable)
    valid image even value (by simpa [patchByte] using pc) (by simpa [patchByte] using known)
  simpa only [writeAdvanced_patch_commute] using result.1

theorem load_0_peer {p : Placement} {s : Machine} {base peer address : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (aligned : address.toNat % 8 = 0)
    (loan : ∃ r ∈ inputs, Span r address 8) (pointer : (prepared base 0 s).regs.get? .x10 = some address)
    (inputApart : ∀ i < 8, p.physical (address + BitVec.ofNat 64 i) ≠ peer)
    (pc : s.regs.get? .PC = some (sitePC base 0)) :
    Replay base (patchByte s peer byte) [siteAt 0]
      (patchByte (writeAdvanced base 0 s .x5 (mappedBytes (p.view s) address 8)) peer byte) := by
  have stable := peer_stable p s peer byte ordinary
  have image := image_peer p s base peer byte loaded separate
  have result := (Frame.refl p output (patchByte s peer byte)).load_0 (boundary.rebase stable)
    valid image even (by simpa [patchByte] using pc) aligned loan
    (by simpa [prepared_patch_commute, patchByte] using pointer)
  simpa only [mappedBytes_patch_peer p s peer address byte 8 inputApart, writeAdvanced_patch_commute] using result.1

theorem load_1_peer {p : Placement} {s : Machine} {base peer address : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (aligned : address.toNat % 8 = 0)
    (loan : ∃ r ∈ inputs, Span r address 8) (pointer : (prepared base 1 s).regs.get? .x11 = some address)
    (inputApart : ∀ i < 8, p.physical (address + BitVec.ofNat 64 i) ≠ peer)
    (pc : s.regs.get? .PC = some (sitePC base 1)) :
    Replay base (patchByte s peer byte) [siteAt 1]
      (patchByte (writeAdvanced base 1 s .x6 (mappedBytes (p.view s) address 8)) peer byte) := by
  have stable := peer_stable p s peer byte ordinary
  have image := image_peer p s base peer byte loaded separate
  have result := (Frame.refl p output (patchByte s peer byte)).load_1 (boundary.rebase stable)
    valid image even (by simpa [patchByte] using pc) aligned loan
    (by simpa [prepared_patch_commute, patchByte] using pointer)
  simpa only [mappedBytes_patch_peer p s peer address byte 8 inputApart, writeAdvanced_patch_commute] using result.1

theorem load_2_peer {p : Placement} {s : Machine} {base peer address : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (aligned : address.toNat % 8 = 0)
    (loan : ∃ r ∈ inputs, Span r address 8) (pointer : (prepared base 2 s).regs.get? .x12 = some address)
    (inputApart : ∀ i < 8, p.physical (address + BitVec.ofNat 64 i) ≠ peer)
    (pc : s.regs.get? .PC = some (sitePC base 2)) :
    Replay base (patchByte s peer byte) [siteAt 2]
      (patchByte (writeAdvanced base 2 s .x7 (mappedBytes (p.view s) address 8)) peer byte) := by
  have stable := peer_stable p s peer byte ordinary
  have image := image_peer p s base peer byte loaded separate
  have result := (Frame.refl p output (patchByte s peer byte)).load_2 (boundary.rebase stable)
    valid image even (by simpa [patchByte] using pc) aligned loan
    (by simpa [prepared_patch_commute, patchByte] using pointer)
  simpa only [mappedBytes_patch_peer p s peer address byte 8 inputApart, writeAdvanced_patch_commute] using result.1

theorem load_3_peer {p : Placement} {s : Machine} {base peer address : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (aligned : address.toNat % 8 = 0)
    (loan : ∃ r ∈ inputs, Span r address 8) (pointer : (prepared base 3 s).regs.get? .x13 = some address)
    (inputApart : ∀ i < 8, p.physical (address + BitVec.ofNat 64 i) ≠ peer)
    (pc : s.regs.get? .PC = some (sitePC base 3)) :
    Replay base (patchByte s peer byte) [siteAt 3]
      (patchByte (writeAdvanced base 3 s .x28 (mappedBytes (p.view s) address 8)) peer byte) := by
  have stable := peer_stable p s peer byte ordinary
  have image := image_peer p s base peer byte loaded separate
  have result := (Frame.refl p output (patchByte s peer byte)).load_3 (boundary.rebase stable)
    valid image even (by simpa [patchByte] using pc) aligned loan
    (by simpa [prepared_patch_commute, patchByte] using pointer)
  simpa only [mappedBytes_patch_peer p s peer address byte 8 inputApart, writeAdvanced_patch_commute] using result.1

theorem store_5_peer {p : Placement} {s : Machine} {base out peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 5))
    (known : (prepared base 5 s).regs.get? .x5 = some value)
    (pointer : (prepared base 5 s).regs.get? .x14 = some out)
    (inside : output.Contains (out + 1#64)) (apart : peer ≠ p.physical (out + 1#64)) :
    Replay base (patchByte s peer byte) [siteAt 5]
      (patchByte (put (patchByte (prepared base 5 s) (p.physical (out + 1#64)) (value.truncate 8))
        .PC (sequentialTarget base 5)) peer byte) := by
  have stable := peer_stable p s peer byte ordinary
  have image := image_peer p s base peer byte loaded separate
  have result := (Frame.refl p output (patchByte s peer byte)).store_5 (boundary.rebase stable)
    valid image even value (by simpa [patchByte] using pc)
    (by simpa [prepared_patch_commute, patchByte] using known)
    (by simpa [prepared_patch_commute, patchByte] using pointer) inside
  simpa only [prepared_patch_commute, patchByte_commute _ _ _ _ _ apart, put_patch_commute] using result.1

theorem store_7_peer {p : Placement} {s : Machine} {base out peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 7))
    (known : (prepared base 7 s).regs.get? .x29 = some value)
    (pointer : (prepared base 7 s).regs.get? .x14 = some out)
    (inside : output.Contains (out + 2#64)) (apart : peer ≠ p.physical (out + 2#64)) :
    Replay base (patchByte s peer byte) [siteAt 7]
      (patchByte (put (patchByte (prepared base 7 s) (p.physical (out + 2#64)) (value.truncate 8))
        .PC (sequentialTarget base 7)) peer byte) := by
  have stable := peer_stable p s peer byte ordinary
  have image := image_peer p s base peer byte loaded separate
  have result := (Frame.refl p output (patchByte s peer byte)).store_7 (boundary.rebase stable)
    valid image even value (by simpa [patchByte] using pc)
    (by simpa [prepared_patch_commute, patchByte] using known)
    (by simpa [prepared_patch_commute, patchByte] using pointer) inside
  simpa only [prepared_patch_commute, patchByte_commute _ _ _ _ _ apart, put_patch_commute] using result.1

theorem store_8_peer {p : Placement} {s : Machine} {base out peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 8))
    (known : (prepared base 8 s).regs.get? .x6 = some value)
    (pointer : (prepared base 8 s).regs.get? .x14 = some out)
    (inside : output.Contains (out + 3#64)) (apart : peer ≠ p.physical (out + 3#64)) :
    Replay base (patchByte s peer byte) [siteAt 8]
      (patchByte (put (patchByte (prepared base 8 s) (p.physical (out + 3#64)) (value.truncate 8))
        .PC (sequentialTarget base 8)) peer byte) := by
  have stable := peer_stable p s peer byte ordinary
  have image := image_peer p s base peer byte loaded separate
  have result := (Frame.refl p output (patchByte s peer byte)).store_8 (boundary.rebase stable)
    valid image even value (by simpa [patchByte] using pc)
    (by simpa [prepared_patch_commute, patchByte] using known)
    (by simpa [prepared_patch_commute, patchByte] using pointer) inside
  simpa only [prepared_patch_commute, patchByte_commute _ _ _ _ _ apart, put_patch_commute] using result.1

theorem store_10_peer {p : Placement} {s : Machine} {base out peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 10))
    (known : (prepared base 10 s).regs.get? .x29 = some value)
    (pointer : (prepared base 10 s).regs.get? .x14 = some out)
    (inside : output.Contains (out + 4#64)) (apart : peer ≠ p.physical (out + 4#64)) :
    Replay base (patchByte s peer byte) [siteAt 10]
      (patchByte (put (patchByte (prepared base 10 s) (p.physical (out + 4#64)) (value.truncate 8))
        .PC (sequentialTarget base 10)) peer byte) := by
  have stable := peer_stable p s peer byte ordinary
  have image := image_peer p s base peer byte loaded separate
  have result := (Frame.refl p output (patchByte s peer byte)).store_10 (boundary.rebase stable)
    valid image even value (by simpa [patchByte] using pc)
    (by simpa [prepared_patch_commute, patchByte] using known)
    (by simpa [prepared_patch_commute, patchByte] using pointer) inside
  simpa only [prepared_patch_commute, patchByte_commute _ _ _ _ _ apart, put_patch_commute] using result.1

theorem store_12_peer {p : Placement} {s : Machine} {base out peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 12))
    (known : (prepared base 12 s).regs.get? .x29 = some value)
    (pointer : (prepared base 12 s).regs.get? .x14 = some out)
    (inside : output.Contains (out + 5#64)) (apart : peer ≠ p.physical (out + 5#64)) :
    Replay base (patchByte s peer byte) [siteAt 12]
      (patchByte (put (patchByte (prepared base 12 s) (p.physical (out + 5#64)) (value.truncate 8))
        .PC (sequentialTarget base 12)) peer byte) := by
  have stable := peer_stable p s peer byte ordinary
  have image := image_peer p s base peer byte loaded separate
  have result := (Frame.refl p output (patchByte s peer byte)).store_12 (boundary.rebase stable)
    valid image even value (by simpa [patchByte] using pc)
    (by simpa [prepared_patch_commute, patchByte] using known)
    (by simpa [prepared_patch_commute, patchByte] using pointer) inside
  simpa only [prepared_patch_commute, patchByte_commute _ _ _ _ _ apart, put_patch_commute] using result.1

theorem store_14_peer {p : Placement} {s : Machine} {base out peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 14))
    (known : (prepared base 14 s).regs.get? .x29 = some value)
    (pointer : (prepared base 14 s).regs.get? .x14 = some out)
    (inside : output.Contains (out + 6#64)) (apart : peer ≠ p.physical (out + 6#64)) :
    Replay base (patchByte s peer byte) [siteAt 14]
      (patchByte (put (patchByte (prepared base 14 s) (p.physical (out + 6#64)) (value.truncate 8))
        .PC (sequentialTarget base 14)) peer byte) := by
  have stable := peer_stable p s peer byte ordinary
  have image := image_peer p s base peer byte loaded separate
  have result := (Frame.refl p output (patchByte s peer byte)).store_14 (boundary.rebase stable)
    valid image even value (by simpa [patchByte] using pc)
    (by simpa [prepared_patch_commute, patchByte] using known)
    (by simpa [prepared_patch_commute, patchByte] using pointer) inside
  simpa only [prepared_patch_commute, patchByte_commute _ _ _ _ _ apart, put_patch_commute] using result.1

theorem store_15_peer {p : Placement} {s : Machine} {base out peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 15))
    (known : (prepared base 15 s).regs.get? .x7 = some value)
    (pointer : (prepared base 15 s).regs.get? .x14 = some out)
    (inside : output.Contains (out + 7#64)) (apart : peer ≠ p.physical (out + 7#64)) :
    Replay base (patchByte s peer byte) [siteAt 15]
      (patchByte (put (patchByte (prepared base 15 s) (p.physical (out + 7#64)) (value.truncate 8))
        .PC (sequentialTarget base 15)) peer byte) := by
  have stable := peer_stable p s peer byte ordinary
  have image := image_peer p s base peer byte loaded separate
  have result := (Frame.refl p output (patchByte s peer byte)).store_15 (boundary.rebase stable)
    valid image even value (by simpa [patchByte] using pc)
    (by simpa [prepared_patch_commute, patchByte] using known)
    (by simpa [prepared_patch_commute, patchByte] using pointer) inside
  simpa only [prepared_patch_commute, patchByte_commute _ _ _ _ _ apart, put_patch_commute] using result.1

theorem store_17_peer {p : Placement} {s : Machine} {base out peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 17))
    (known : (prepared base 17 s).regs.get? .x29 = some value)
    (pointer : (prepared base 17 s).regs.get? .x14 = some out)
    (inside : output.Contains (out + 8#64)) (apart : peer ≠ p.physical (out + 8#64)) :
    Replay base (patchByte s peer byte) [siteAt 17]
      (patchByte (put (patchByte (prepared base 17 s) (p.physical (out + 8#64)) (value.truncate 8))
        .PC (sequentialTarget base 17)) peer byte) := by
  have stable := peer_stable p s peer byte ordinary
  have image := image_peer p s base peer byte loaded separate
  have result := (Frame.refl p output (patchByte s peer byte)).store_17 (boundary.rebase stable)
    valid image even value (by simpa [patchByte] using pc)
    (by simpa [prepared_patch_commute, patchByte] using known)
    (by simpa [prepared_patch_commute, patchByte] using pointer) inside
  simpa only [prepared_patch_commute, patchByte_commute _ _ _ _ _ apart, put_patch_commute] using result.1

theorem store_19_peer {p : Placement} {s : Machine} {base out peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 19))
    (known : (prepared base 19 s).regs.get? .x29 = some value)
    (pointer : (prepared base 19 s).regs.get? .x14 = some out)
    (inside : output.Contains (out + 9#64)) (apart : peer ≠ p.physical (out + 9#64)) :
    Replay base (patchByte s peer byte) [siteAt 19]
      (patchByte (put (patchByte (prepared base 19 s) (p.physical (out + 9#64)) (value.truncate 8))
        .PC (sequentialTarget base 19)) peer byte) := by
  have stable := peer_stable p s peer byte ordinary
  have image := image_peer p s base peer byte loaded separate
  have result := (Frame.refl p output (patchByte s peer byte)).store_19 (boundary.rebase stable)
    valid image even value (by simpa [patchByte] using pc)
    (by simpa [prepared_patch_commute, patchByte] using known)
    (by simpa [prepared_patch_commute, patchByte] using pointer) inside
  simpa only [prepared_patch_commute, patchByte_commute _ _ _ _ _ apart, put_patch_commute] using result.1

theorem store_21_peer {p : Placement} {s : Machine} {base out peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 21))
    (known : (prepared base 21 s).regs.get? .x29 = some value)
    (pointer : (prepared base 21 s).regs.get? .x14 = some out)
    (inside : output.Contains (out + 10#64)) (apart : peer ≠ p.physical (out + 10#64)) :
    Replay base (patchByte s peer byte) [siteAt 21]
      (patchByte (put (patchByte (prepared base 21 s) (p.physical (out + 10#64)) (value.truncate 8))
        .PC (sequentialTarget base 21)) peer byte) := by
  have stable := peer_stable p s peer byte ordinary
  have image := image_peer p s base peer byte loaded separate
  have result := (Frame.refl p output (patchByte s peer byte)).store_21 (boundary.rebase stable)
    valid image even value (by simpa [patchByte] using pc)
    (by simpa [prepared_patch_commute, patchByte] using known)
    (by simpa [prepared_patch_commute, patchByte] using pointer) inside
  simpa only [prepared_patch_commute, patchByte_commute _ _ _ _ _ apart, put_patch_commute] using result.1

theorem store_22_peer {p : Placement} {s : Machine} {base out peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 22))
    (known : (prepared base 22 s).regs.get? .x28 = some value)
    (pointer : (prepared base 22 s).regs.get? .x14 = some out)
    (inside : output.Contains (out + 11#64)) (apart : peer ≠ p.physical (out + 11#64)) :
    Replay base (patchByte s peer byte) [siteAt 22]
      (patchByte (put (patchByte (prepared base 22 s) (p.physical (out + 11#64)) (value.truncate 8))
        .PC (sequentialTarget base 22)) peer byte) := by
  have stable := peer_stable p s peer byte ordinary
  have image := image_peer p s base peer byte loaded separate
  have result := (Frame.refl p output (patchByte s peer byte)).store_22 (boundary.rebase stable)
    valid image even value (by simpa [patchByte] using pc)
    (by simpa [prepared_patch_commute, patchByte] using known)
    (by simpa [prepared_patch_commute, patchByte] using pointer) inside
  simpa only [prepared_patch_commute, patchByte_commute _ _ _ _ _ apart, put_patch_commute] using result.1

theorem store_zero_peer {p : Placement} {s : Machine} {base out peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 4))
    (pointer : (prepared base 4 s).regs.get? .x14 = some out)
    (inside : output.Contains (out + 0#64)) (apart : peer ≠ p.physical (out + 0#64)) :
    Replay base (patchByte s peer byte) [siteAt 4]
      (patchByte (put (patchByte (prepared base 4 s) (p.physical (out + 0#64)) 0#8)
        .PC (sequentialTarget base 4)) peer byte) := by
  have stable := peer_stable p s peer byte ordinary
  have image := image_peer p s base peer byte loaded separate
  have result := (Frame.refl p output (patchByte s peer byte)).store_zero (boundary.rebase stable)
    valid image even (by simpa [patchByte] using pc)
    (by simpa [prepared_patch_commute, patchByte] using pointer) inside
  simpa only [prepared_patch_commute, patchByte_commute _ _ _ _ _ apart, put_patch_commute] using result.1

theorem zero_peer {p : Placement} {s : Machine} {base peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 23)) :
    Replay base (patchByte s peer byte) [siteAt 23]
      (patchByte (writeAdvanced base 23 s .x10 0#64) peer byte) := by
  have stable := peer_stable p s peer byte ordinary
  have image := image_peer p s base peer byte loaded separate
  have result := (Frame.refl p output (patchByte s peer byte)).zero (boundary.rebase stable)
    valid image even (by simpa [patchByte] using pc)
  simpa only [writeAdvanced_patch_commute] using result.1

theorem return_peer {p : Placement} {s : Machine} {base peer target : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 24))
    (link : s.regs.get? .x1 = some target) (aligned : Sail.BitVec.access target 0 = 0#1) :
    Replay base (patchByte s peer byte) [siteAt 24]
      (patchByte (put (put (prepared base 24 s) .nextPC target) .PC target) peer byte) := by
  have stable := peer_stable p s peer byte ordinary
  have image := image_peer p s base peer byte loaded separate
  have result := (Frame.refl p output (patchByte s peer byte)).return_ (boundary.rebase stable)
    valid image even target (by simpa [patchByte] using pc) (by simpa [patchByte] using link) aligned
  simpa only [prepared_patch_commute, put_patch_commute] using result.1

/-- Each retirement records a separately proved peer-locality property. -/
inductive LocalReplay (base : Address) (safe : Address → Prop) : Machine → List Site → Machine → Prop
  | done (s : Machine) : LocalReplay base safe s [] s
  | next {s t u : Machine} {event : Site} {events : List Site}
      (step : Replay base s [event] t)
      (locality : ∀ peer byte, safe peer → Replay base (patchByte s peer byte) [event] (patchByte t peer byte))
      (rest : LocalReplay base safe t events u) : LocalReplay base safe s (event :: events) u

theorem LocalReplay.trans {base : Address} {safe : Address → Prop} {s t u : Machine}
    {xs ys : List Site} (left : LocalReplay base safe s xs t)
    (right : LocalReplay base safe t ys u) : LocalReplay base safe s (xs ++ ys) u := by
  induction left with
  | done _ => exact right
  | next step locality rest ih => exact .next step locality (ih right)

theorem LocalReplay.patch {base peer : Address} {byte : BitVec 8} {safe : Address → Prop}
    {s t : Machine} {events : List Site} (run : LocalReplay base safe s events t)
    (allowed : safe peer) : Replay base (patchByte s peer byte) events (patchByte t peer byte) := by
  induction run with
  | done _ => exact .done _
  | next step locality rest ih => exact (locality peer byte allowed).trans ih

/-- Peer bytes belong to ordinary RAM and are disjoint from executable code,
input loans and the output extent, including all physical aliases. -/
structure PeerSafe (p : Placement) (base : Address) (inputs : List Region)
    (output : Region) (peer : Address) : Prop where
  ordinary : p.ordinary peer
  code : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer
  input : ∀ address, (∃ r ∈ inputs, Span r address 8) →
    ∀ i < 8, p.physical (address + BitVec.ofNat 64 i) ≠ peer
  output : ∀ address, output.Contains address → peer ≠ p.physical address

abbrev applyPeerWrites := Libp2p.VarintLength.RISCV64.applyPeerWrites

theorem peer_batch_stable (p : Placement) (s : Machine) (writes : List (Address × BitVec 8))
    (ordinary : ∀ w ∈ writes, p.ordinary w.1) : Stable p s (applyPeerWrites s writes) := by
  induction writes generalizing s with
  | nil => exact Stable.refl p s
  | cons w rest ih =>
    have head := ordinary w (by simp)
    have tail : ∀ v ∈ rest, p.ordinary v.1 := by intro v mem; exact ordinary v (by simp [mem])
    change Stable p s (applyPeerWrites (patchByte s w.1 w.2) rest)
    exact (peer_stable p s w.1 w.2 head).trans (ih _ tail)

theorem mappedBytes_peers (p : Placement) (s : Machine) (address : Address) (n : Nat)
    (writes : List (Address × BitVec 8))
    (apart : ∀ w ∈ writes, ∀ i < n, p.physical (address + BitVec.ofNat 64 i) ≠ w.1) :
    mappedBytes (p.view (applyPeerWrites s writes)) address n = mappedBytes (p.view s) address n :=
  Libp2p.VarintLength.RISCV64.mappedBytes_peers p s address n writes apart

theorem image_peers (p : Placement) (s : Machine) (base : Address) (writes : List (Address × BitVec 8))
    (loaded : ImageMapped (p.view s) base)
    (apart : ∀ w ∈ writes, ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ w.1) :
    ImageMapped (p.view (applyPeerWrites s writes)) base := by
  induction writes generalizing s with
  | nil => exact loaded
  | cons w rest ih =>
    have head := apart w (by simp)
    have tail : ∀ v ∈ rest, ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ v.1 := by
      intro v mem; exact apart v (by simp [mem])
    change ImageMapped (p.view (applyPeerWrites (patchByte s w.1 w.2) rest)) base
    exact ih _ (image_peer p s base w.1 w.2 loaded head) tail

theorem put_peers_commute (s : Machine) (writes : List (Address × BitVec 8))
    (r : Register) (v : RegisterType r) :
    put (applyPeerWrites s writes) r v = applyPeerWrites (put s r v) writes := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change put (applyPeerWrites (patchByte s w.1 w.2) rest) r v =
      applyPeerWrites (patchByte (put s r v) w.1 w.2) rest
    exact ih _

theorem prepared_peers_commute (base : Address) (site : Fin 25) (s : Machine)
    (writes : List (Address × BitVec 8)) :
    prepared base site (applyPeerWrites s writes) = applyPeerWrites (prepared base site s) writes := by
  simp only [prepared, put_peers_commute]

theorem writeAdvanced_peers_commute (base : Address) (site : Fin 25) (s : Machine)
    (writes : List (Address × BitVec 8)) (r : Register) (v : RegisterType r) :
    writeAdvanced base site (applyPeerWrites s writes) r v =
      applyPeerWrites (writeAdvanced base site s r v) writes := by
  simp only [writeAdvanced, prepared_peers_commute, put_peers_commute]

theorem patchByte_peers_commute (s : Machine) (address : Address) (value : BitVec 8)
    (writes : List (Address × BitVec 8)) (apart : ∀ w ∈ writes, w.1 ≠ address) :
    patchByte (applyPeerWrites s writes) address value = applyPeerWrites (patchByte s address value) writes := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    have head := apart w (by simp)
    have tail : ∀ v ∈ rest, v.1 ≠ address := by intro v mem; exact apart v (by simp [mem])
    change patchByte (applyPeerWrites (patchByte s w.1 w.2) rest) address value =
      applyPeerWrites (patchByte (patchByte s address value) w.1 w.2) rest
    rw [ih _ tail, patchByte_commute s w.1 address w.2 value head]

theorem apply_peers_registers (s : Machine) (writes : List (Address × BitVec 8)) :
    (applyPeerWrites s writes).regs = s.regs := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (applyPeerWrites (patchByte s w.1 w.2) rest).regs = s.regs
    simpa only [patchByte] using ih (patchByte s w.1 w.2)

theorem shift_6_peers {p : Placement} {s : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base inputs output w.1)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 6)) (known : s.regs.get? .x6 = some value) :
    Replay base (applyPeerWrites s writes) [siteAt 6]
      (applyPeerWrites (writeAdvanced base 6 s .x29 (value >>> 8)) writes) := by
  have stable := peer_batch_stable p s writes (fun w h => (safe w h).ordinary)
  have image := image_peers p s base writes loaded (fun w h => (safe w h).code)
  have result := (Frame.refl p output (applyPeerWrites s writes)).shift_6 (boundary.rebase stable)
    valid image even value (by simpa [apply_peers_registers] using pc) (by simpa [apply_peers_registers] using known)
  simpa only [writeAdvanced_peers_commute] using result.1

theorem shift_9_peers {p : Placement} {s : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base inputs output w.1)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 9)) (known : s.regs.get? .x7 = some value) :
    Replay base (applyPeerWrites s writes) [siteAt 9]
      (applyPeerWrites (writeAdvanced base 9 s .x29 (value >>> 24)) writes) := by
  have stable := peer_batch_stable p s writes (fun w h => (safe w h).ordinary)
  have image := image_peers p s base writes loaded (fun w h => (safe w h).code)
  have result := (Frame.refl p output (applyPeerWrites s writes)).shift_9 (boundary.rebase stable)
    valid image even value (by simpa [apply_peers_registers] using pc) (by simpa [apply_peers_registers] using known)
  simpa only [writeAdvanced_peers_commute] using result.1

theorem shift_11_peers {p : Placement} {s : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base inputs output w.1)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 11)) (known : s.regs.get? .x7 = some value) :
    Replay base (applyPeerWrites s writes) [siteAt 11]
      (applyPeerWrites (writeAdvanced base 11 s .x29 (value >>> 16)) writes) := by
  have stable := peer_batch_stable p s writes (fun w h => (safe w h).ordinary)
  have image := image_peers p s base writes loaded (fun w h => (safe w h).code)
  have result := (Frame.refl p output (applyPeerWrites s writes)).shift_11 (boundary.rebase stable)
    valid image even value (by simpa [apply_peers_registers] using pc) (by simpa [apply_peers_registers] using known)
  simpa only [writeAdvanced_peers_commute] using result.1

theorem shift_13_peers {p : Placement} {s : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base inputs output w.1)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 13)) (known : s.regs.get? .x7 = some value) :
    Replay base (applyPeerWrites s writes) [siteAt 13]
      (applyPeerWrites (writeAdvanced base 13 s .x29 (value >>> 8)) writes) := by
  have stable := peer_batch_stable p s writes (fun w h => (safe w h).ordinary)
  have image := image_peers p s base writes loaded (fun w h => (safe w h).code)
  have result := (Frame.refl p output (applyPeerWrites s writes)).shift_13 (boundary.rebase stable)
    valid image even value (by simpa [apply_peers_registers] using pc) (by simpa [apply_peers_registers] using known)
  simpa only [writeAdvanced_peers_commute] using result.1

theorem shift_16_peers {p : Placement} {s : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base inputs output w.1)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 16)) (known : s.regs.get? .x28 = some value) :
    Replay base (applyPeerWrites s writes) [siteAt 16]
      (applyPeerWrites (writeAdvanced base 16 s .x29 (value >>> 24)) writes) := by
  have stable := peer_batch_stable p s writes (fun w h => (safe w h).ordinary)
  have image := image_peers p s base writes loaded (fun w h => (safe w h).code)
  have result := (Frame.refl p output (applyPeerWrites s writes)).shift_16 (boundary.rebase stable)
    valid image even value (by simpa [apply_peers_registers] using pc) (by simpa [apply_peers_registers] using known)
  simpa only [writeAdvanced_peers_commute] using result.1

theorem shift_18_peers {p : Placement} {s : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base inputs output w.1)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 18)) (known : s.regs.get? .x28 = some value) :
    Replay base (applyPeerWrites s writes) [siteAt 18]
      (applyPeerWrites (writeAdvanced base 18 s .x29 (value >>> 16)) writes) := by
  have stable := peer_batch_stable p s writes (fun w h => (safe w h).ordinary)
  have image := image_peers p s base writes loaded (fun w h => (safe w h).code)
  have result := (Frame.refl p output (applyPeerWrites s writes)).shift_18 (boundary.rebase stable)
    valid image even value (by simpa [apply_peers_registers] using pc) (by simpa [apply_peers_registers] using known)
  simpa only [writeAdvanced_peers_commute] using result.1

theorem shift_20_peers {p : Placement} {s : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base inputs output w.1)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 20)) (known : s.regs.get? .x28 = some value) :
    Replay base (applyPeerWrites s writes) [siteAt 20]
      (applyPeerWrites (writeAdvanced base 20 s .x29 (value >>> 8)) writes) := by
  have stable := peer_batch_stable p s writes (fun w h => (safe w h).ordinary)
  have image := image_peers p s base writes loaded (fun w h => (safe w h).code)
  have result := (Frame.refl p output (applyPeerWrites s writes)).shift_20 (boundary.rebase stable)
    valid image even value (by simpa [apply_peers_registers] using pc) (by simpa [apply_peers_registers] using known)
  simpa only [writeAdvanced_peers_commute] using result.1

theorem load_0_peers {p : Placement} {s : Machine} {base address : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base inputs output w.1)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (aligned : address.toNat % 8 = 0)
    (loan : ∃ r ∈ inputs, Span r address 8) (pointer : (prepared base 0 s).regs.get? .x10 = some address)
    (pc : s.regs.get? .PC = some (sitePC base 0)) :
    Replay base (applyPeerWrites s writes) [siteAt 0]
      (applyPeerWrites (writeAdvanced base 0 s .x5 (mappedBytes (p.view s) address 8)) writes) := by
  have stable := peer_batch_stable p s writes (fun w h => (safe w h).ordinary)
  have image := image_peers p s base writes loaded (fun w h => (safe w h).code)
  have result := (Frame.refl p output (applyPeerWrites s writes)).load_0 (boundary.rebase stable)
    valid image even (by simpa [apply_peers_registers] using pc) aligned loan
    (by simpa [prepared_peers_commute, apply_peers_registers] using pointer)
  have input := mappedBytes_peers p s address 8 writes (fun w h => (safe w h).input address loan)
  simpa only [input, writeAdvanced_peers_commute] using result.1

theorem load_1_peers {p : Placement} {s : Machine} {base address : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base inputs output w.1)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (aligned : address.toNat % 8 = 0)
    (loan : ∃ r ∈ inputs, Span r address 8) (pointer : (prepared base 1 s).regs.get? .x11 = some address)
    (pc : s.regs.get? .PC = some (sitePC base 1)) :
    Replay base (applyPeerWrites s writes) [siteAt 1]
      (applyPeerWrites (writeAdvanced base 1 s .x6 (mappedBytes (p.view s) address 8)) writes) := by
  have stable := peer_batch_stable p s writes (fun w h => (safe w h).ordinary)
  have image := image_peers p s base writes loaded (fun w h => (safe w h).code)
  have result := (Frame.refl p output (applyPeerWrites s writes)).load_1 (boundary.rebase stable)
    valid image even (by simpa [apply_peers_registers] using pc) aligned loan
    (by simpa [prepared_peers_commute, apply_peers_registers] using pointer)
  have input := mappedBytes_peers p s address 8 writes (fun w h => (safe w h).input address loan)
  simpa only [input, writeAdvanced_peers_commute] using result.1

theorem load_2_peers {p : Placement} {s : Machine} {base address : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base inputs output w.1)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (aligned : address.toNat % 8 = 0)
    (loan : ∃ r ∈ inputs, Span r address 8) (pointer : (prepared base 2 s).regs.get? .x12 = some address)
    (pc : s.regs.get? .PC = some (sitePC base 2)) :
    Replay base (applyPeerWrites s writes) [siteAt 2]
      (applyPeerWrites (writeAdvanced base 2 s .x7 (mappedBytes (p.view s) address 8)) writes) := by
  have stable := peer_batch_stable p s writes (fun w h => (safe w h).ordinary)
  have image := image_peers p s base writes loaded (fun w h => (safe w h).code)
  have result := (Frame.refl p output (applyPeerWrites s writes)).load_2 (boundary.rebase stable)
    valid image even (by simpa [apply_peers_registers] using pc) aligned loan
    (by simpa [prepared_peers_commute, apply_peers_registers] using pointer)
  have input := mappedBytes_peers p s address 8 writes (fun w h => (safe w h).input address loan)
  simpa only [input, writeAdvanced_peers_commute] using result.1

theorem load_3_peers {p : Placement} {s : Machine} {base address : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base inputs output w.1)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (aligned : address.toNat % 8 = 0)
    (loan : ∃ r ∈ inputs, Span r address 8) (pointer : (prepared base 3 s).regs.get? .x13 = some address)
    (pc : s.regs.get? .PC = some (sitePC base 3)) :
    Replay base (applyPeerWrites s writes) [siteAt 3]
      (applyPeerWrites (writeAdvanced base 3 s .x28 (mappedBytes (p.view s) address 8)) writes) := by
  have stable := peer_batch_stable p s writes (fun w h => (safe w h).ordinary)
  have image := image_peers p s base writes loaded (fun w h => (safe w h).code)
  have result := (Frame.refl p output (applyPeerWrites s writes)).load_3 (boundary.rebase stable)
    valid image even (by simpa [apply_peers_registers] using pc) aligned loan
    (by simpa [prepared_peers_commute, apply_peers_registers] using pointer)
  have input := mappedBytes_peers p s address 8 writes (fun w h => (safe w h).input address loan)
  simpa only [input, writeAdvanced_peers_commute] using result.1

theorem store_5_peers {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base inputs output w.1)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 5))
    (known : (prepared base 5 s).regs.get? .x5 = some value)
    (pointer : (prepared base 5 s).regs.get? .x14 = some out)
    (inside : output.Contains (out + 1#64)) :
    Replay base (applyPeerWrites s writes) [siteAt 5]
      (applyPeerWrites (put (patchByte (prepared base 5 s) (p.physical (out + 1#64)) (value.truncate 8))
        .PC (sequentialTarget base 5)) writes) := by
  have stable := peer_batch_stable p s writes (fun w h => (safe w h).ordinary)
  have image := image_peers p s base writes loaded (fun w h => (safe w h).code)
  have result := (Frame.refl p output (applyPeerWrites s writes)).store_5 (boundary.rebase stable)
    valid image even value (by simpa [apply_peers_registers] using pc)
    (by simpa [prepared_peers_commute, apply_peers_registers] using known)
    (by simpa [prepared_peers_commute, apply_peers_registers] using pointer) inside
  have apart : ∀ w ∈ writes, w.1 ≠ p.physical (out + 1#64) := fun w h => (safe w h).output _ inside
  simpa only [prepared_peers_commute, patchByte_peers_commute _ _ _ _ apart, put_peers_commute] using result.1

theorem store_7_peers {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base inputs output w.1)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 7))
    (known : (prepared base 7 s).regs.get? .x29 = some value)
    (pointer : (prepared base 7 s).regs.get? .x14 = some out)
    (inside : output.Contains (out + 2#64)) :
    Replay base (applyPeerWrites s writes) [siteAt 7]
      (applyPeerWrites (put (patchByte (prepared base 7 s) (p.physical (out + 2#64)) (value.truncate 8))
        .PC (sequentialTarget base 7)) writes) := by
  have stable := peer_batch_stable p s writes (fun w h => (safe w h).ordinary)
  have image := image_peers p s base writes loaded (fun w h => (safe w h).code)
  have result := (Frame.refl p output (applyPeerWrites s writes)).store_7 (boundary.rebase stable)
    valid image even value (by simpa [apply_peers_registers] using pc)
    (by simpa [prepared_peers_commute, apply_peers_registers] using known)
    (by simpa [prepared_peers_commute, apply_peers_registers] using pointer) inside
  have apart : ∀ w ∈ writes, w.1 ≠ p.physical (out + 2#64) := fun w h => (safe w h).output _ inside
  simpa only [prepared_peers_commute, patchByte_peers_commute _ _ _ _ apart, put_peers_commute] using result.1

theorem store_8_peers {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base inputs output w.1)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 8))
    (known : (prepared base 8 s).regs.get? .x6 = some value)
    (pointer : (prepared base 8 s).regs.get? .x14 = some out)
    (inside : output.Contains (out + 3#64)) :
    Replay base (applyPeerWrites s writes) [siteAt 8]
      (applyPeerWrites (put (patchByte (prepared base 8 s) (p.physical (out + 3#64)) (value.truncate 8))
        .PC (sequentialTarget base 8)) writes) := by
  have stable := peer_batch_stable p s writes (fun w h => (safe w h).ordinary)
  have image := image_peers p s base writes loaded (fun w h => (safe w h).code)
  have result := (Frame.refl p output (applyPeerWrites s writes)).store_8 (boundary.rebase stable)
    valid image even value (by simpa [apply_peers_registers] using pc)
    (by simpa [prepared_peers_commute, apply_peers_registers] using known)
    (by simpa [prepared_peers_commute, apply_peers_registers] using pointer) inside
  have apart : ∀ w ∈ writes, w.1 ≠ p.physical (out + 3#64) := fun w h => (safe w h).output _ inside
  simpa only [prepared_peers_commute, patchByte_peers_commute _ _ _ _ apart, put_peers_commute] using result.1

theorem store_10_peers {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base inputs output w.1)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 10))
    (known : (prepared base 10 s).regs.get? .x29 = some value)
    (pointer : (prepared base 10 s).regs.get? .x14 = some out)
    (inside : output.Contains (out + 4#64)) :
    Replay base (applyPeerWrites s writes) [siteAt 10]
      (applyPeerWrites (put (patchByte (prepared base 10 s) (p.physical (out + 4#64)) (value.truncate 8))
        .PC (sequentialTarget base 10)) writes) := by
  have stable := peer_batch_stable p s writes (fun w h => (safe w h).ordinary)
  have image := image_peers p s base writes loaded (fun w h => (safe w h).code)
  have result := (Frame.refl p output (applyPeerWrites s writes)).store_10 (boundary.rebase stable)
    valid image even value (by simpa [apply_peers_registers] using pc)
    (by simpa [prepared_peers_commute, apply_peers_registers] using known)
    (by simpa [prepared_peers_commute, apply_peers_registers] using pointer) inside
  have apart : ∀ w ∈ writes, w.1 ≠ p.physical (out + 4#64) := fun w h => (safe w h).output _ inside
  simpa only [prepared_peers_commute, patchByte_peers_commute _ _ _ _ apart, put_peers_commute] using result.1

theorem store_12_peers {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base inputs output w.1)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 12))
    (known : (prepared base 12 s).regs.get? .x29 = some value)
    (pointer : (prepared base 12 s).regs.get? .x14 = some out)
    (inside : output.Contains (out + 5#64)) :
    Replay base (applyPeerWrites s writes) [siteAt 12]
      (applyPeerWrites (put (patchByte (prepared base 12 s) (p.physical (out + 5#64)) (value.truncate 8))
        .PC (sequentialTarget base 12)) writes) := by
  have stable := peer_batch_stable p s writes (fun w h => (safe w h).ordinary)
  have image := image_peers p s base writes loaded (fun w h => (safe w h).code)
  have result := (Frame.refl p output (applyPeerWrites s writes)).store_12 (boundary.rebase stable)
    valid image even value (by simpa [apply_peers_registers] using pc)
    (by simpa [prepared_peers_commute, apply_peers_registers] using known)
    (by simpa [prepared_peers_commute, apply_peers_registers] using pointer) inside
  have apart : ∀ w ∈ writes, w.1 ≠ p.physical (out + 5#64) := fun w h => (safe w h).output _ inside
  simpa only [prepared_peers_commute, patchByte_peers_commute _ _ _ _ apart, put_peers_commute] using result.1

theorem store_14_peers {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base inputs output w.1)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 14))
    (known : (prepared base 14 s).regs.get? .x29 = some value)
    (pointer : (prepared base 14 s).regs.get? .x14 = some out)
    (inside : output.Contains (out + 6#64)) :
    Replay base (applyPeerWrites s writes) [siteAt 14]
      (applyPeerWrites (put (patchByte (prepared base 14 s) (p.physical (out + 6#64)) (value.truncate 8))
        .PC (sequentialTarget base 14)) writes) := by
  have stable := peer_batch_stable p s writes (fun w h => (safe w h).ordinary)
  have image := image_peers p s base writes loaded (fun w h => (safe w h).code)
  have result := (Frame.refl p output (applyPeerWrites s writes)).store_14 (boundary.rebase stable)
    valid image even value (by simpa [apply_peers_registers] using pc)
    (by simpa [prepared_peers_commute, apply_peers_registers] using known)
    (by simpa [prepared_peers_commute, apply_peers_registers] using pointer) inside
  have apart : ∀ w ∈ writes, w.1 ≠ p.physical (out + 6#64) := fun w h => (safe w h).output _ inside
  simpa only [prepared_peers_commute, patchByte_peers_commute _ _ _ _ apart, put_peers_commute] using result.1

theorem store_15_peers {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base inputs output w.1)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 15))
    (known : (prepared base 15 s).regs.get? .x7 = some value)
    (pointer : (prepared base 15 s).regs.get? .x14 = some out)
    (inside : output.Contains (out + 7#64)) :
    Replay base (applyPeerWrites s writes) [siteAt 15]
      (applyPeerWrites (put (patchByte (prepared base 15 s) (p.physical (out + 7#64)) (value.truncate 8))
        .PC (sequentialTarget base 15)) writes) := by
  have stable := peer_batch_stable p s writes (fun w h => (safe w h).ordinary)
  have image := image_peers p s base writes loaded (fun w h => (safe w h).code)
  have result := (Frame.refl p output (applyPeerWrites s writes)).store_15 (boundary.rebase stable)
    valid image even value (by simpa [apply_peers_registers] using pc)
    (by simpa [prepared_peers_commute, apply_peers_registers] using known)
    (by simpa [prepared_peers_commute, apply_peers_registers] using pointer) inside
  have apart : ∀ w ∈ writes, w.1 ≠ p.physical (out + 7#64) := fun w h => (safe w h).output _ inside
  simpa only [prepared_peers_commute, patchByte_peers_commute _ _ _ _ apart, put_peers_commute] using result.1

theorem store_17_peers {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base inputs output w.1)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 17))
    (known : (prepared base 17 s).regs.get? .x29 = some value)
    (pointer : (prepared base 17 s).regs.get? .x14 = some out)
    (inside : output.Contains (out + 8#64)) :
    Replay base (applyPeerWrites s writes) [siteAt 17]
      (applyPeerWrites (put (patchByte (prepared base 17 s) (p.physical (out + 8#64)) (value.truncate 8))
        .PC (sequentialTarget base 17)) writes) := by
  have stable := peer_batch_stable p s writes (fun w h => (safe w h).ordinary)
  have image := image_peers p s base writes loaded (fun w h => (safe w h).code)
  have result := (Frame.refl p output (applyPeerWrites s writes)).store_17 (boundary.rebase stable)
    valid image even value (by simpa [apply_peers_registers] using pc)
    (by simpa [prepared_peers_commute, apply_peers_registers] using known)
    (by simpa [prepared_peers_commute, apply_peers_registers] using pointer) inside
  have apart : ∀ w ∈ writes, w.1 ≠ p.physical (out + 8#64) := fun w h => (safe w h).output _ inside
  simpa only [prepared_peers_commute, patchByte_peers_commute _ _ _ _ apart, put_peers_commute] using result.1

theorem store_19_peers {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base inputs output w.1)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 19))
    (known : (prepared base 19 s).regs.get? .x29 = some value)
    (pointer : (prepared base 19 s).regs.get? .x14 = some out)
    (inside : output.Contains (out + 9#64)) :
    Replay base (applyPeerWrites s writes) [siteAt 19]
      (applyPeerWrites (put (patchByte (prepared base 19 s) (p.physical (out + 9#64)) (value.truncate 8))
        .PC (sequentialTarget base 19)) writes) := by
  have stable := peer_batch_stable p s writes (fun w h => (safe w h).ordinary)
  have image := image_peers p s base writes loaded (fun w h => (safe w h).code)
  have result := (Frame.refl p output (applyPeerWrites s writes)).store_19 (boundary.rebase stable)
    valid image even value (by simpa [apply_peers_registers] using pc)
    (by simpa [prepared_peers_commute, apply_peers_registers] using known)
    (by simpa [prepared_peers_commute, apply_peers_registers] using pointer) inside
  have apart : ∀ w ∈ writes, w.1 ≠ p.physical (out + 9#64) := fun w h => (safe w h).output _ inside
  simpa only [prepared_peers_commute, patchByte_peers_commute _ _ _ _ apart, put_peers_commute] using result.1

theorem store_21_peers {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base inputs output w.1)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 21))
    (known : (prepared base 21 s).regs.get? .x29 = some value)
    (pointer : (prepared base 21 s).regs.get? .x14 = some out)
    (inside : output.Contains (out + 10#64)) :
    Replay base (applyPeerWrites s writes) [siteAt 21]
      (applyPeerWrites (put (patchByte (prepared base 21 s) (p.physical (out + 10#64)) (value.truncate 8))
        .PC (sequentialTarget base 21)) writes) := by
  have stable := peer_batch_stable p s writes (fun w h => (safe w h).ordinary)
  have image := image_peers p s base writes loaded (fun w h => (safe w h).code)
  have result := (Frame.refl p output (applyPeerWrites s writes)).store_21 (boundary.rebase stable)
    valid image even value (by simpa [apply_peers_registers] using pc)
    (by simpa [prepared_peers_commute, apply_peers_registers] using known)
    (by simpa [prepared_peers_commute, apply_peers_registers] using pointer) inside
  have apart : ∀ w ∈ writes, w.1 ≠ p.physical (out + 10#64) := fun w h => (safe w h).output _ inside
  simpa only [prepared_peers_commute, patchByte_peers_commute _ _ _ _ apart, put_peers_commute] using result.1

theorem store_22_peers {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base inputs output w.1)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : s.regs.get? .PC = some (sitePC base 22))
    (known : (prepared base 22 s).regs.get? .x28 = some value)
    (pointer : (prepared base 22 s).regs.get? .x14 = some out)
    (inside : output.Contains (out + 11#64)) :
    Replay base (applyPeerWrites s writes) [siteAt 22]
      (applyPeerWrites (put (patchByte (prepared base 22 s) (p.physical (out + 11#64)) (value.truncate 8))
        .PC (sequentialTarget base 22)) writes) := by
  have stable := peer_batch_stable p s writes (fun w h => (safe w h).ordinary)
  have image := image_peers p s base writes loaded (fun w h => (safe w h).code)
  have result := (Frame.refl p output (applyPeerWrites s writes)).store_22 (boundary.rebase stable)
    valid image even value (by simpa [apply_peers_registers] using pc)
    (by simpa [prepared_peers_commute, apply_peers_registers] using known)
    (by simpa [prepared_peers_commute, apply_peers_registers] using pointer) inside
  have apart : ∀ w ∈ writes, w.1 ≠ p.physical (out + 11#64) := fun w h => (safe w h).output _ inside
  simpa only [prepared_peers_commute, patchByte_peers_commute _ _ _ _ apart, put_peers_commute] using result.1

theorem store_zero_peers {p : Placement} {s : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base inputs output w.1)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 4))
    (pointer : (prepared base 4 s).regs.get? .x14 = some out) (inside : output.Contains (out + 0#64)) :
    Replay base (applyPeerWrites s writes) [siteAt 4]
      (applyPeerWrites (put (patchByte (prepared base 4 s) (p.physical (out + 0#64)) 0#8)
        .PC (sequentialTarget base 4)) writes) := by
  have stable := peer_batch_stable p s writes (fun w h => (safe w h).ordinary)
  have image := image_peers p s base writes loaded (fun w h => (safe w h).code)
  have result := (Frame.refl p output (applyPeerWrites s writes)).store_zero (boundary.rebase stable)
    valid image even (by simpa [apply_peers_registers] using pc)
    (by simpa [prepared_peers_commute, apply_peers_registers] using pointer) inside
  have apart : ∀ w ∈ writes, w.1 ≠ p.physical (out + 0#64) := fun w h => (safe w h).output _ inside
  simpa only [prepared_peers_commute, patchByte_peers_commute _ _ _ _ apart, put_peers_commute] using result.1

theorem zero_peers {p : Placement} {s : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base inputs output w.1)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 23)) :
    Replay base (applyPeerWrites s writes) [siteAt 23]
      (applyPeerWrites (writeAdvanced base 23 s .x10 0#64) writes) := by
  have stable := peer_batch_stable p s writes (fun w h => (safe w h).ordinary)
  have image := image_peers p s base writes loaded (fun w h => (safe w h).code)
  have result := (Frame.refl p output (applyPeerWrites s writes)).zero (boundary.rebase stable)
    valid image even (by simpa [apply_peers_registers] using pc)
  simpa only [writeAdvanced_peers_commute] using result.1

theorem return_peers {p : Placement} {s : Machine} {base target : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base inputs output w.1)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 24))
    (link : s.regs.get? .x1 = some target) (aligned : Sail.BitVec.access target 0 = 0#1) :
    Replay base (applyPeerWrites s writes) [siteAt 24]
      (applyPeerWrites (put (put (prepared base 24 s) .nextPC target) .PC target) writes) := by
  have stable := peer_batch_stable p s writes (fun w h => (safe w h).ordinary)
  have image := image_peers p s base writes loaded (fun w h => (safe w h).code)
  have result := (Frame.refl p output (applyPeerWrites s writes)).return_ (boundary.rebase stable)
    valid image even target (by simpa [apply_peers_registers] using pc) (by simpa [apply_peers_registers] using link) aligned
  simpa only [prepared_peers_commute, put_peers_commute] using result.1

theorem applyPeerWrites_append (s : Machine) (a b : List (Address × BitVec 8)) :
    applyPeerWrites s (a ++ b) = applyPeerWrites (applyPeerWrites s a) b := by
  simp [Libp2p.VarintLength.RISCV64.applyPeerWrites, List.foldl_append]

/-- Each instruction remains local after every finite prefix of permitted peer writes. -/
inductive ClosedReplay (base : Address) (safe : Address → Prop) : Machine → List Site → Machine → Prop
  | done (s : Machine) : ClosedReplay base safe s [] s
  | next {s t u : Machine} {event : Site} {events : List Site}
      (step : ∀ writes, (∀ w ∈ writes, safe w.1) →
        Replay base (applyPeerWrites s writes) [event] (applyPeerWrites t writes))
      (rest : ClosedReplay base safe t events u) : ClosedReplay base safe s (event :: events) u

theorem ClosedReplay.prefix {base : Address} {safe : Address → Prop} {s t : Machine}
    {events : List Site} (run : ClosedReplay base safe s events t)
    (writes : List (Address × BitVec 8)) (allowed : ∀ w ∈ writes, safe w.1) :
    ClosedReplay base safe (applyPeerWrites s writes) events (applyPeerWrites t writes) := by
  induction run with
  | done _ => exact .done _
  | next step rest ih =>
    apply ClosedReplay.next ?_ ih
    intro later permitted
    have both : ∀ w ∈ writes ++ later, safe w.1 := by
      intro w member
      simp only [List.mem_append] at member
      exact member.elim (allowed w) (permitted w)
    simpa only [applyPeerWrites_append] using step (writes ++ later) both

theorem ClosedReplay.trans {base : Address} {safe : Address → Prop} {s t u : Machine}
    {xs ys : List Site} (left : ClosedReplay base safe s xs t)
    (right : ClosedReplay base safe t ys u) : ClosedReplay base safe s (xs ++ ys) u := by
  induction left with
  | done _ => exact right
  | next step rest ih => exact .next step (ih right)

/-- A scheduler may insert arbitrary permitted peer byte stores between instructions. -/
inductive Interleaves (base : Address) (safe : Address → Prop) : Machine → List Site → Machine → Prop
  | done (s : Machine) : Interleaves base safe s [] s
  | cpu {s t u : Machine} {event : Site} {events : List Site}
      (step : Replay base s [event] t) (rest : Interleaves base safe t events u) :
      Interleaves base safe s (event :: events) u
  | peer {s t : Machine} {events : List Site} (a : Address) (b : BitVec 8)
      (allowed : safe a) (rest : Interleaves base safe (patchByte s a b) events t) :
      Interleaves base safe s events t

theorem Interleaves.peers_before {base : Address} {safe : Address → Prop} {s t : Machine}
    {events : List Site} (writes : List (Address × BitVec 8))
    (allowed : ∀ w ∈ writes, safe w.1)
    (run : Interleaves base safe (applyPeerWrites s writes) events t) : Interleaves base safe s events t := by
  induction writes generalizing s with
  | nil => exact run
  | cons w rest ih =>
    apply Interleaves.peer w.1 w.2 (allowed w (by simp))
    apply ih (by intro v member; exact allowed v (by simp [member]))
    exact run

/-- Given proved closed locality, all finite slots of peer stores have the serial result. -/
theorem ClosedReplay.schedule {base : Address} {safe : Address → Prop} {s t : Machine}
    {events : List Site} (run : ClosedReplay base safe s events t)
    (slots : List (List (Address × BitVec 8))) (size : slots.length = events.length + 1)
    (allowed : ∀ w ∈ slots.flatten, safe w.1) :
    Interleaves base safe s events (applyPeerWrites t slots.flatten) := by
  induction events generalizing s t slots with
  | nil =>
    cases run with
    | done state =>
      cases slots with
      | nil => simp at size
      | cons first rest =>
        have nil : rest = [] := by cases rest <;> simp_all
        subst rest
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
        apply Interleaves.peers_before first
        · intro w member; apply allowed w; simp [member]
        · exact .done _
  | cons event events ih =>
    cases run with
    | next step rest =>
      cases slots with
      | nil => simp at size
      | cons first later =>
        have laterSize : later.length = events.length + 1 := by simpa using size
        have firstAllowed : ∀ w ∈ first, safe w.1 := by intro w member; apply allowed w; simp [member]
        have laterAllowed : ∀ w ∈ later.flatten, safe w.1 := by intro w member; apply allowed w; simp [member]
        have prefixed := rest.prefix first firstAllowed
        have scheduled := ih prefixed later laterSize laterAllowed
        have one := Interleaves.cpu (step first firstAllowed) scheduled
        have all := Interleaves.peers_before first firstAllowed one
        simpa only [List.flatten_cons, applyPeerWrites_append] using all

end Libp2p.YamuxHeader.RISCV64
