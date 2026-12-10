import Proofs.VarintLengthRISCV64Output

set_option linter.unusedSimpArgs false

namespace Libp2p.VarintLength.RISCV64
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- Physical writes to separate bytes commute. -/
theorem patchByte_commute (s : Machine) (a b : Address) (x y : BitVec 8)
    (apart : a ≠ b) : patchByte (patchByte s a x) b y = patchByte (patchByte s b y) a x := by
  have apartNat : a.toNat ≠ b.toNat := fun h => apart (BitVec.eq_of_toNat_eq h)
  have memEq : (s.mem.insert a.toNat x).insert b.toNat y =
      (s.mem.insert b.toNat y).insert a.toNat x := by
    apply Std.ExtHashMap.ext_getElem?
    intro key
    by_cases ka : key = a.toNat
    · subst key
      simp only [Std.ExtHashMap.getElem?_insert, beq_iff_eq, apartNat, apartNat.symm, if_false, if_true]
    · by_cases kb : key = b.toNat
      · subst key
        simp only [Std.ExtHashMap.getElem?_insert, beq_iff_eq, apartNat, apartNat.symm, if_false, if_true]
      · simp only [Std.ExtHashMap.getElem?_insert, beq_iff_eq, ka, kb, Ne.symm ka, Ne.symm kb, if_false, if_true]
  simp only [patchByte]
  rw [memEq]

/-- An output word commutes with every peer byte write outside that word. -/
theorem patchWord_commute_peer (s : Machine) (physical peer value : Address) (byte : BitVec 8)
    (apart : ∀ i < 8, peer ≠ physical + BitVec.ofNat 64 i) :
    patchWord (patchByte s peer byte) physical value = patchByte (patchWord s physical value) peer byte := by
  have fold (indices : List Nat) (bound : ∀ i ∈ indices, i < 8) (state : Machine) :
      indices.foldl (fun m i => patchByte m (physical + BitVec.ofNat 64 i)
        ((value >>> (8 * i)).setWidth 8)) (patchByte state peer byte) =
      patchByte (indices.foldl (fun m i => patchByte m (physical + BitVec.ofNat 64 i)
        ((value >>> (8 * i)).setWidth 8)) state) peer byte := by
    induction indices generalizing state with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.foldl_cons]
      rw [patchByte_commute state peer (physical + BitVec.ofNat 64 i) byte _
        (apart i (bound i (by simp)))]
      exact ih (by intro j hj; exact bound j (by simp [hj])) _
  exact fold (List.range 8) (by intro i hi; simpa using hi) s

/-- A peer byte write leaves a disjoint mapped byte unchanged. -/
theorem view_patch_peer (p : Placement) (s : Machine) (peer address : Address) (byte : BitVec 8)
    (apart : p.physical address ≠ peer) :
    (p.view (patchByte s peer byte)).byteAt address = (p.view s).byteAt address := by
  have unequal : peer.toNat ≠ (p.physical address).toNat := fun h =>
    apart (BitVec.eq_of_toNat_eq h).symm
  simp [Placement.view, patchByte, Std.ExtHashMap.getElem?_insert, unequal]

/-- Every byte in a read span is stable under a disjoint peer write. -/
theorem mappedBytes_patch_peer (p : Placement) (s : Machine) (peer address : Address) (byte : BitVec 8)
    (n : Nat) (apart : ∀ i < n, p.physical (address + BitVec.ofNat 64 i) ≠ peer) :
    mappedBytes (p.view (patchByte s peer byte)) address n = mappedBytes (p.view s) address n := by
  induction n using Nat.strongRecOn generalizing address with
  | ind n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero =>
        simpa [mappedBytes] using view_patch_peer p s peer address byte (by simpa using apart 0 (by decide))
      | succ n =>
        simp only [mappedBytes]
        rw [view_patch_peer p s peer address byte (by simpa using apart 0 (by omega))]
        rw [ih (n + 1) (by omega) (address + 1#64) (by
          intro i hi
          have h := apart (i + 1) (by omega)
          simpa [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)] using h)]

/-- Stable platform guarantees can be reused after an ordinary peer write. -/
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
  contiguousOutput := boundary.contiguousOutput
  ordinaryOutput := boundary.ordinaryOutput
  separateCode := boundary.separateCode
  distinctOutput := boundary.distinctOutput

def applyPeerWrites (s : Machine) (writes : List (Address × BitVec 8)) : Machine :=
  writes.foldl (fun m w => patchByte m w.1 w.2) s

set_option maxHeartbeats 4000000 in
/-- Any finite disjoint peer-write sequence commutes with the output store. -/
theorem patchWord_commute_peers (s : Machine) (physical value : Address)
    (writes : List (Address × BitVec 8))
    (apart : ∀ w ∈ writes, ∀ i < 8, w.1 ≠ physical + BitVec.ofNat 64 i) :
    patchWord (applyPeerWrites s writes) physical value =
      applyPeerWrites (patchWord s physical value) writes := by
  induction writes generalizing s with
  | nil => simp only [applyPeerWrites, List.foldl_nil]
  | cons w rest ih =>
    have head := apart w (by simp)
    have tail : ∀ v ∈ rest, ∀ i < 8, v.1 ≠ physical + BitVec.ofNat 64 i := by
      intro v mem; exact apart v (by simp [mem])
    change patchWord (applyPeerWrites (patchByte s w.1 w.2) rest) physical value =
      applyPeerWrites (patchByte (patchWord s physical value) w.1 w.2) rest
    rw [ih _ tail, patchWord_commute_peer s physical w.1 value w.2 head]

/-- Disjoint peer writes preserve every byte of a mapped input span. -/
theorem mappedBytes_peers (p : Placement) (s : Machine) (address : Address) (n : Nat)
    (writes : List (Address × BitVec 8))
    (apart : ∀ w ∈ writes, ∀ i < n, p.physical (address + BitVec.ofNat 64 i) ≠ w.1) :
    mappedBytes (p.view (applyPeerWrites s writes)) address n = mappedBytes (p.view s) address n := by
  induction writes generalizing s with
  | nil => simp only [applyPeerWrites, List.foldl_nil]
  | cons w rest ih =>
    have head := apart w (by simp)
    have tail : ∀ v ∈ rest, ∀ i < n, p.physical (address + BitVec.ofNat 64 i) ≠ v.1 := by
      intro v mem; exact apart v (by simp [mem])
    change mappedBytes (p.view (applyPeerWrites (patchByte s w.1 w.2) rest)) address n = _
    rw [ih _ tail, mappedBytes_patch_peer p s w.1 address w.2 n head]

/-- Arbitrary writes to ordinary peer RAM preserve platform metadata. -/
theorem stable_peers (p : Placement) (s : Machine) (writes : List (Address × BitVec 8))
    (ordinary : ∀ w ∈ writes, p.ordinary w.1) : Stable p s (applyPeerWrites s writes) := by
  induction writes generalizing s with
  | nil => exact Stable.refl p s
  | cons w rest ih =>
    have head : p.ordinary w.1 := ordinary w (by simp)
    have tail : ∀ v ∈ rest, p.ordinary v.1 := by intro v mem; exact ordinary v (by simp [mem])
    change Stable p s (applyPeerWrites (patchByte s w.1 w.2) rest)
    apply Stable.trans ?_ (ih _ tail)
    exact ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert head w.2⟩

/-- Peer writes outside the code backing preserve the loaded instruction image. -/
theorem imageMapped_peers (p : Placement) (s : Machine) (base : Address)
    (writes : List (Address × BitVec 8)) (loaded : ImageMapped (p.view s) base)
    (apart : ∀ w ∈ writes, ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ w.1) :
    ImageMapped (p.view (applyPeerWrites s writes)) base := by
  induction writes generalizing s with
  | nil => exact loaded
  | cons w rest ih =>
    have head := apart w (by simp)
    have tail : ∀ v ∈ rest, ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ v.1 := by
      intro v mem; exact apart v (by simp [mem])
    change ImageMapped (p.view (applyPeerWrites (patchByte s w.1 w.2) rest)) base
    apply ih _ ?_ tail
    intro i hi
    rw [view_patch_peer p s w.1 (base + BitVec.ofNat 64 i) w.2 (head i hi)]
    exact loaded i hi

/-- Composing a proved one-step locality property yields locality for any replay.
    This theorem deliberately leaves the instruction-specific locality obligation explicit. -/
theorem Replay.patch_of_locality {base peer : Address} {byte : BitVec 8}
    {s t : Machine} {trace : List Observation} (run : Replay base s trace t)
    (locality : ∀ before after event, Replay base before [event] after →
      Replay base (patchByte before peer byte) [event] (patchByte after peer byte)) :
    Replay base (patchByte s peer byte) trace (patchByte t peer byte) := by
  induction run with
  | done state => exact .done _
  | next site member pc fetched decoded retired rest ih =>
    have step : Replay base _ [observe base site _] _ :=
      .next site member pc fetched decoded retired (.done _)
    exact (locality _ _ _ step).trans ih

/-- Register and PC updates commute with physical peer RAM writes. -/
theorem put_patch_commute (s : Machine) (peer : Address) (byte : BitVec 8)
    (r : LeanRV64D.Register) (v : LeanRV64D.RegisterType r) :
    put (patchByte s peer byte) r v = patchByte (put s r v) peer byte := rfl

theorem prepared_patch_commute (base : Address) (site : Fin 10) (s : Machine)
    (peer : Address) (byte : BitVec 8) :
    prepared base site (patchByte s peer byte) = patchByte (prepared base site s) peer byte := by
  simp only [prepared, put_patch_commute]

theorem writeAdvanced_patch_commute (base : Address) (site : Fin 10) (s : Machine)
    (peer : Address) (byte : BitVec 8) (r : LeanRV64D.Register) (v : LeanRV64D.RegisterType r) :
    writeAdvanced base site (patchByte s peer byte) r v =
      patchByte (writeAdvanced base site s r v) peer byte := by
  simp only [writeAdvanced, prepared_patch_commute, put_patch_commute]

/-- The fetched initialization instruction commutes with a disjoint ordinary peer byte. -/
theorem initialize_peer {p : Placement} {s : Machine} {base peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 1)) :
    Replay base (patchByte s peer byte) [observe base (siteAt 1) s]
      (patchByte (writeAdvanced base 1 s .x6 1#64) peer byte) := by
  have stable : Stable p s (patchByte s peer byte) :=
    ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩
  have image : ImageMapped (p.view (patchByte s peer byte)) base := by
    intro i hi
    rw [view_patch_peer p s peer _ byte (separate i hi)]
    exact loaded i hi
  have result := (Frame.refl p output (patchByte s peer byte)).initialize (boundary.rebase stable)
    valid image even (by simpa [patchByte] using pc)
  simpa only [writeAdvanced_patch_commute] using result.1

/-- The fetched threshold instruction commutes with a disjoint ordinary peer byte. -/
theorem threshold_peer {p : Placement} {s : Machine} {base peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 2)) :
    Replay base (patchByte s peer byte) [observe base (siteAt 2) s]
      (patchByte (writeAdvanced base 2 s .x7 128#64) peer byte) := by
  have stable : Stable p s (patchByte s peer byte) :=
    ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩
  have image : ImageMapped (p.view (patchByte s peer byte)) base := by
    intro i hi
    rw [view_patch_peer p s peer _ byte (separate i hi)]
    exact loaded i hi
  have result := (Frame.refl p output (patchByte s peer byte)).threshold (boundary.rebase stable)
    valid image even (by simpa [patchByte] using pc)
  simpa only [writeAdvanced_patch_commute] using result.1

/-- The fetched status instruction commutes with a disjoint ordinary peer byte. -/
theorem zero_peer {p : Placement} {s : Machine} {base peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 8)) :
    Replay base (patchByte s peer byte) [observe base (siteAt 8) s]
      (patchByte (writeAdvanced base 8 s .x10 0#64) peer byte) := by
  have stable : Stable p s (patchByte s peer byte) :=
    ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩
  have image : ImageMapped (p.view (patchByte s peer byte)) base := by
    intro i hi
    rw [view_patch_peer p s peer _ byte (separate i hi)]
    exact loaded i hi
  have result := (Frame.refl p output (patchByte s peer byte)).zero (boundary.rebase stable)
    valid image even (by simpa [patchByte] using pc)
  simpa only [writeAdvanced_patch_commute] using result.1

/-- The fetched shift instruction commutes with a disjoint ordinary peer byte. -/
theorem shift_peer {p : Placement} {s : Machine} {base peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : Address) (known : s.regs.get? .x5 = some value) (pc : s.regs.get? .PC = some (sitePC base 4)) :
    Replay base (patchByte s peer byte) [observe base (siteAt 4) s]
      (patchByte (writeAdvanced base 4 s .x5 (value >>> 7)) peer byte) := by
  have stable : Stable p s (patchByte s peer byte) :=
    ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩
  have image : ImageMapped (p.view (patchByte s peer byte)) base := by
    intro i hi
    rw [view_patch_peer p s peer _ byte (separate i hi)]
    exact loaded i hi
  have result := (Frame.refl p output (patchByte s peer byte)).shift (boundary.rebase stable)
    valid image even value (by simpa [patchByte] using pc) (by simpa [patchByte] using known)
  simpa only [writeAdvanced_patch_commute] using result.1

/-- The fetched increment instruction commutes with a disjoint ordinary peer byte. -/
theorem increment_peer {p : Placement} {s : Machine} {base peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : Address) (known : s.regs.get? .x6 = some value) (pc : s.regs.get? .PC = some (sitePC base 5)) :
    Replay base (patchByte s peer byte) [observe base (siteAt 5) s]
      (patchByte (writeAdvanced base 5 s .x6 (value + 1#64)) peer byte) := by
  have stable : Stable p s (patchByte s peer byte) :=
    ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩
  have image : ImageMapped (p.view (patchByte s peer byte)) base := by
    intro i hi
    rw [view_patch_peer p s peer _ byte (separate i hi)]
    exact loaded i hi
  have result := (Frame.refl p output (patchByte s peer byte)).increment (boundary.rebase stable)
    valid image even value (by simpa [patchByte] using pc) (by simpa [patchByte] using known)
  simpa only [writeAdvanced_patch_commute] using result.1


/-- The fetched back-edge instruction commutes with a disjoint ordinary peer byte. -/
theorem back_peer {p : Placement} {s : Machine} {base peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (aligned : Sail.BitVec.access (sitePC base 6 - 10#64) 0 = 0#1) (pc : s.regs.get? .PC = some (sitePC base 6)) :
    Replay base (patchByte s peer byte) [observe base (siteAt 6) s]
      (patchByte (put (put (prepared base 6 s) .nextPC (sitePC base 6 - 10#64)) .PC (sitePC base 6 - 10#64)) peer byte) := by
  have stable : Stable p s (patchByte s peer byte) :=
    ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩
  have image : ImageMapped (p.view (patchByte s peer byte)) base := by
    intro i hi
    rw [view_patch_peer p s peer _ byte (separate i hi)]
    exact loaded i hi
  have result := (Frame.refl p output (patchByte s peer byte)).back (boundary.rebase stable)
    valid image even (by simpa [patchByte] using pc) aligned
  simpa only [prepared_patch_commute, put_patch_commute] using result.1

/-- The fetched return instruction commutes with a disjoint ordinary peer byte. -/
theorem return_peer {p : Placement} {s : Machine} {base peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (target : Address) (link : s.regs.get? .x1 = some target) (aligned : Sail.BitVec.access target 0 = 0#1) (pc : s.regs.get? .PC = some (sitePC base 9)) :
    Replay base (patchByte s peer byte) [observe base (siteAt 9) s]
      (patchByte (put (put (prepared base 9 s) .nextPC target) .PC target) peer byte) := by
  have stable : Stable p s (patchByte s peer byte) :=
    ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩
  have image : ImageMapped (p.view (patchByte s peer byte)) base := by
    intro i hi
    rw [view_patch_peer p s peer _ byte (separate i hi)]
    exact loaded i hi
  have result := (Frame.refl p output (patchByte s peer byte)).return_ (boundary.rebase stable)
    valid image even target (by simpa [patchByte] using pc) (by simpa [patchByte] using link) aligned
  simpa only [prepared_patch_commute, put_patch_commute] using result.1


/-- The fetched conditional branch commutes with a disjoint ordinary peer byte. -/
theorem branch_peer {p : Placement} {s : Machine} {base peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : Address) (known : s.regs.get? .x5 = some value) (threshold : s.regs.get? .x7 = some 128#64) (aligned : Sail.BitVec.access (sitePC base 3 + 12#64) 0 = 0#1) (pc : s.regs.get? .PC = some (sitePC base 3)) :
    Replay base (patchByte s peer byte) [observe base (siteAt 3) s]
      (patchByte (put (if value.toNat < 128 then put (prepared base 3 s) .nextPC (sitePC base 3 + 12#64) else prepared base 3 s) .PC (if value.toNat < 128 then sitePC base 3 + 12#64 else sequentialTarget base 3)) peer byte) := by
  have stable : Stable p s (patchByte s peer byte) :=
    ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩
  have image : ImageMapped (p.view (patchByte s peer byte)) base := by
    intro i hi
    rw [view_patch_peer p s peer _ byte (separate i hi)]
    exact loaded i hi
  have result := (Frame.refl p output (patchByte s peer byte)).branch (boundary.rebase stable)
    valid image even value (by simpa [patchByte] using pc) (by simpa [patchByte] using known) (by simpa [patchByte] using threshold) aligned
  by_cases done : value.toNat < 128 <;>
    simpa only [done, if_true, if_false, prepared_patch_commute, put_patch_commute] using result.1


/-- The fetched input load commutes with a disjoint ordinary peer byte. -/
theorem load_peer {p : Placement} {s : Machine} {base peer address : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (aligned : address.toNat % 8 = 0) (loan : ∃ r ∈ inputs, Span r address 8) (pointer : (prepared base 0 s).regs.get? .x10 = some address)
    (inputApart : ∀ i < 8, p.physical (address + BitVec.ofNat 64 i) ≠ peer) (pc : s.regs.get? .PC = some (sitePC base 0)) :
    Replay base (patchByte s peer byte) [observe base (siteAt 0) s]
      (patchByte (writeAdvanced base 0 s .x5 (mappedBytes (p.view s) address 8)) peer byte) := by
  have stable : Stable p s (patchByte s peer byte) :=
    ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩
  have image : ImageMapped (p.view (patchByte s peer byte)) base := by
    intro i hi
    rw [view_patch_peer p s peer _ byte (separate i hi)]
    exact loaded i hi
  have result := (Frame.refl p output (patchByte s peer byte)).load (boundary.rebase stable)
    valid image even (by simpa [patchByte] using pc) aligned loan (by simpa [prepared_patch_commute, patchByte] using pointer)
  simpa only [mappedBytes_patch_peer p s peer address byte 8 inputApart, writeAdvanced_patch_commute] using result.1


/-- The fetched output store commutes with a disjoint ordinary peer byte. -/
theorem store_peer {p : Placement} {s : Machine} {base peer address : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : Address) (known : s.regs.get? .x6 = some value)
    (aligned : address.toNat % 8 = 0) (inside : Span output address 8)
    (pointer : (prepared base 7 s).regs.get? .x11 = some address)
    (outputApart : ∀ i < 8, peer ≠ p.physical address + BitVec.ofNat 64 i) (pc : s.regs.get? .PC = some (sitePC base 7)) :
    Replay base (patchByte s peer byte) [observe base (siteAt 7) s]
      (patchByte (put (patchWord (prepared base 7 s) (p.physical address) value) .PC (sequentialTarget base 7)) peer byte) := by
  have stable : Stable p s (patchByte s peer byte) :=
    ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩
  have image : ImageMapped (p.view (patchByte s peer byte)) base := by
    intro i hi
    rw [view_patch_peer p s peer _ byte (separate i hi)]
    exact loaded i hi
  have result := (Frame.refl p output (patchByte s peer byte)).store (boundary.rebase stable)
    valid image even value (by simpa [patchByte] using pc) (by simpa [patchByte] using known) aligned inside (by simpa [prepared_patch_commute, patchByte] using pointer)
  simpa only [prepared_patch_commute, patchWord_commute_peer _ _ _ _ _ outputApart, put_patch_commute] using result.1


/-- Replay records the proved locality of each actually retired instruction. -/
inductive LocalReplay (base : Address) (safe : Address → Prop) : Machine → List Observation → Machine → Prop
  | done (s : Machine) : LocalReplay base safe s [] s
  | next {s t u : Machine} {event : Observation} {events : List Observation}
      (step : Replay base s [event] t)
      (locality : ∀ peer byte, safe peer → Replay base (patchByte s peer byte) [event] (patchByte t peer byte))
      (rest : LocalReplay base safe t events u) : LocalReplay base safe s (event :: events) u

theorem LocalReplay.trans {base : Address} {safe : Address → Prop} {s t u : Machine}
    {xs ys : List Observation} (left : LocalReplay base safe s xs t)
    (right : LocalReplay base safe t ys u) : LocalReplay base safe s (xs ++ ys) u := by
  induction left with
  | done _ => exact right
  | next step locality rest ih => exact .next step locality (ih right)

theorem LocalReplay.patch {base peer : Address} {byte : BitVec 8} {safe : Address → Prop}
    {s t : Machine} {events : List Observation} (run : LocalReplay base safe s events t)
    (allowed : safe peer) : Replay base (patchByte s peer byte) events (patchByte t peer byte) := by
  induction run with
  | done _ => exact .done _
  | next step locality rest ih => exact (locality peer byte allowed).trans ih

theorem applyPeerWrites_append (s : Machine) (a b : List (Address × BitVec 8)) :
    applyPeerWrites s (a ++ b) = applyPeerWrites (applyPeerWrites s a) b := by
  simp [applyPeerWrites, List.foldl_append]

/-- Each instruction remains local after every finite prefix of permitted peer writes. -/
inductive ClosedReplay (base : Address) (safe : Address → Prop) : Machine → List Observation → Machine → Prop
  | done (s : Machine) : ClosedReplay base safe s [] s
  | next {s t u : Machine} {event : Observation} {events : List Observation}
      (step : ∀ writes, (∀ w ∈ writes, safe w.1) →
        Replay base (applyPeerWrites s writes) [event] (applyPeerWrites t writes))
      (rest : ClosedReplay base safe t events u) : ClosedReplay base safe s (event :: events) u

theorem ClosedReplay.prefix {base : Address} {safe : Address → Prop} {s t : Machine}
    {events : List Observation} (run : ClosedReplay base safe s events t)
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

/-- A scheduler may insert arbitrary permitted peer byte stores between instructions. -/
inductive Interleaves (base : Address) (safe : Address → Prop) : Machine → List Observation → Machine → Prop
  | done (s : Machine) : Interleaves base safe s [] s
  | cpu {s t u : Machine} {event : Observation} {events : List Observation}
      (step : Replay base s [event] t) (rest : Interleaves base safe t events u) :
      Interleaves base safe s (event :: events) u
  | peer {s t : Machine} {events : List Observation} (a : Address) (b : BitVec 8)
      (allowed : safe a) (rest : Interleaves base safe (patchByte s a b) events t) :
      Interleaves base safe s events t

theorem Interleaves.peers_before {base : Address} {safe : Address → Prop} {s t : Machine}
    {events : List Observation} (writes : List (Address × BitVec 8))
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
    {events : List Observation} (run : ClosedReplay base safe s events t)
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

/-- Peer writes affect RAM only, so register observations are unchanged. -/
theorem applyPeerWrites_regs (s : Machine) (writes : List (Address × BitVec 8)) :
    (applyPeerWrites s writes).regs = s.regs := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih => exact ih (patchByte s w.1 w.2)

theorem applyPeerWrites_observe (s : Machine) (base : Address) (site : Site)
    (writes : List (Address × BitVec 8)) :
    observe base site (applyPeerWrites s writes) = observe base site s := by
  simp [observe, applyPeerWrites_regs]

theorem writeAdvanced_peers (base : Address) (site : Fin 10) (s : Machine)
    (r : LeanRV64D.Register) (v : LeanRV64D.RegisterType r) (writes : List (Address × BitVec 8)) :
    writeAdvanced base site (applyPeerWrites s writes) r v =
      applyPeerWrites (writeAdvanced base site s r v) writes := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change writeAdvanced base site (applyPeerWrites (patchByte s w.1 w.2) rest) r v =
      applyPeerWrites (patchByte (writeAdvanced base site s r v) w.1 w.2) rest
    rw [ih, writeAdvanced_patch_commute]

theorem put_peers (s : Machine) (r : LeanRV64D.Register) (v : LeanRV64D.RegisterType r)
    (writes : List (Address × BitVec 8)) :
    put (applyPeerWrites s writes) r v = applyPeerWrites (put s r v) writes := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change put (applyPeerWrites (patchByte s w.1 w.2) rest) r v =
      applyPeerWrites (patchByte (put s r v) w.1 w.2) rest
    rw [ih, put_patch_commute]

theorem prepared_peers (base : Address) (site : Fin 10) (s : Machine)
    (writes : List (Address × BitVec 8)) :
    prepared base site (applyPeerWrites s writes) = applyPeerWrites (prepared base site s) writes := by
  simp only [prepared, put_peers]

/-- The caller permits ordinary peer writes disjoint from code, input and output. -/
def PeerSafe (p : Placement) (base input out peer : Address) : Prop :=
  p.ordinary peer ∧
  (∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer) ∧
  (∀ i < 8, p.physical (input + BitVec.ofNat 64 i) ≠ peer) ∧
  (∀ i < 8, peer ≠ p.physical out + BitVec.ofNat 64 i)

theorem peer_context {p : Placement} {s : Machine} {base input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (loaded : ImageMapped (p.view s) base) (writes : List (Address × BitVec 8))
    (safe : ∀ w ∈ writes, PeerSafe p base input out w.1) :
    Boundary p (applyPeerWrites s writes) base inputs output ∧
      ImageMapped (p.view (applyPeerWrites s writes)) base ∧
      mappedBytes (p.view (applyPeerWrites s writes)) input 8 = mappedBytes (p.view s) input 8 := by
  refine ⟨boundary.rebase (stable_peers p s writes (by intro w hw; exact (safe w hw).1)), ?_, ?_⟩
  · exact imageMapped_peers p s base writes loaded (by intro w hw; exact (safe w hw).2.1)
  · exact mappedBytes_peers p s input 8 writes (by intro w hw; exact (safe w hw).2.2.1)

/-- Initialization is local after every permitted peer-write prefix. -/
theorem initialize_closed {p : Placement} {s : Machine} {base input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 1)) :
    ClosedReplay base (PeerSafe p base input out) s [observe base (siteAt 1) s]
      (writeAdvanced base 1 s .x6 1#64) := by
  apply ClosedReplay.next ?_ (.done _)
  intro writes safe
  obtain ⟨b, im, _⟩ := peer_context boundary loaded writes safe
  have run := (Frame.refl p output (applyPeerWrites s writes)).initialize b valid im even (by
    simpa [applyPeerWrites_regs] using pc)
  simpa only [applyPeerWrites_observe, writeAdvanced_peers] using run.1

/-- Threshold is local after every permitted peer-write prefix. -/
theorem threshold_closed {p : Placement} {s : Machine} {base input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 2)) :
    ClosedReplay base (PeerSafe p base input out) s [observe base (siteAt 2) s]
      (writeAdvanced base 2 s .x7 128#64) := by
  apply ClosedReplay.next ?_ (.done _)
  intro writes safe
  obtain ⟨b, im, _⟩ := peer_context boundary loaded writes safe
  have run := (Frame.refl p output (applyPeerWrites s writes)).threshold b valid im even (by
    simpa [applyPeerWrites_regs] using pc)
  simpa only [applyPeerWrites_observe, writeAdvanced_peers] using run.1
/-- Zero is local after every permitted peer-write prefix. -/
theorem zero_closed {p : Placement} {s : Machine} {base input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 8)) :
    ClosedReplay base (PeerSafe p base input out) s [observe base (siteAt 8) s]
      (writeAdvanced base 8 s .x10 0#64) := by
  apply ClosedReplay.next ?_ (.done _)
  intro writes safe
  obtain ⟨b, im, _⟩ := peer_context boundary loaded writes safe
  have run := (Frame.refl p output (applyPeerWrites s writes)).zero b valid im even (by
    simpa [applyPeerWrites_regs] using pc)
  simpa only [applyPeerWrites_observe, writeAdvanced_peers] using run.1

/-- Shift is local after every permitted peer-write prefix. -/
theorem shift_closed {p : Placement} {s : Machine} {base input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : Address) (known : s.regs.get? .x5 = some value) (pc : s.regs.get? .PC = some (sitePC base 4)) :
    ClosedReplay base (PeerSafe p base input out) s [observe base (siteAt 4) s]
      (writeAdvanced base 4 s .x5 (value >>> 7)) := by
  apply ClosedReplay.next ?_ (.done _)
  intro writes safe
  obtain ⟨b, im, _⟩ := peer_context boundary loaded writes safe
  have run := (Frame.refl p output (applyPeerWrites s writes)).shift b valid im even value (by
    simpa [applyPeerWrites_regs] using pc) (by simpa [applyPeerWrites_regs] using known)
  simpa only [applyPeerWrites_observe, writeAdvanced_peers] using run.1

/-- Increment is local after every permitted peer-write prefix. -/
theorem increment_closed {p : Placement} {s : Machine} {base input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : Address) (known : s.regs.get? .x6 = some value) (pc : s.regs.get? .PC = some (sitePC base 5)) :
    ClosedReplay base (PeerSafe p base input out) s [observe base (siteAt 5) s]
      (writeAdvanced base 5 s .x6 (value + 1#64)) := by
  apply ClosedReplay.next ?_ (.done _)
  intro writes safe
  obtain ⟨b, im, _⟩ := peer_context boundary loaded writes safe
  have run := (Frame.refl p output (applyPeerWrites s writes)).increment b valid im even value (by
    simpa [applyPeerWrites_regs] using pc) (by simpa [applyPeerWrites_regs] using known)
  simpa only [applyPeerWrites_observe, writeAdvanced_peers] using run.1


/-- Back-edge is local after every permitted peer-write prefix. -/
theorem back_closed {p : Placement} {s : Machine} {base input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (aligned : Sail.BitVec.access (sitePC base 6 - 10#64) 0 = 0#1) (pc : s.regs.get? .PC = some (sitePC base 6)) :
    ClosedReplay base (PeerSafe p base input out) s [observe base (siteAt 6) s]
      (put (put (prepared base 6 s) .nextPC (sitePC base 6 - 10#64)) .PC (sitePC base 6 - 10#64)) := by
  apply ClosedReplay.next ?_ (.done _)
  intro writes safe
  obtain ⟨b, im, _⟩ := peer_context boundary loaded writes safe
  have run := (Frame.refl p output (applyPeerWrites s writes)).back b valid im even (by
    simpa [applyPeerWrites_regs] using pc) aligned
  simpa only [applyPeerWrites_observe, prepared_peers, put_peers] using run.1

/-- Return is local after every permitted peer-write prefix. -/
theorem return_closed {p : Placement} {s : Machine} {base input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (target : Address) (link : s.regs.get? .x1 = some target) (aligned : Sail.BitVec.access target 0 = 0#1) (pc : s.regs.get? .PC = some (sitePC base 9)) :
    ClosedReplay base (PeerSafe p base input out) s [observe base (siteAt 9) s]
      (put (put (prepared base 9 s) .nextPC target) .PC target) := by
  apply ClosedReplay.next ?_ (.done _)
  intro writes safe
  obtain ⟨b, im, _⟩ := peer_context boundary loaded writes safe
  have run := (Frame.refl p output (applyPeerWrites s writes)).return_ b valid im even target (by
    simpa [applyPeerWrites_regs] using pc) (by simpa [applyPeerWrites_regs] using link) aligned
  simpa only [applyPeerWrites_observe, prepared_peers, put_peers] using run.1


/-- Branch is local after every permitted peer-write prefix. -/
theorem branch_closed {p : Placement} {s : Machine} {base input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : Address) (known : s.regs.get? .x5 = some value) (threshold : s.regs.get? .x7 = some 128#64) (aligned : Sail.BitVec.access (sitePC base 3 + 12#64) 0 = 0#1) (pc : s.regs.get? .PC = some (sitePC base 3)) :
    ClosedReplay base (PeerSafe p base input out) s [observe base (siteAt 3) s]
      (put (if value.toNat < 128 then put (prepared base 3 s) .nextPC (sitePC base 3 + 12#64) else prepared base 3 s) .PC (if value.toNat < 128 then sitePC base 3 + 12#64 else sequentialTarget base 3)) := by
  apply ClosedReplay.next ?_ (.done _)
  intro writes safe
  obtain ⟨b, im, _⟩ := peer_context boundary loaded writes safe
  have run := (Frame.refl p output (applyPeerWrites s writes)).branch b valid im even value (by
    simpa [applyPeerWrites_regs] using pc) (by simpa [applyPeerWrites_regs] using known) (by simpa [applyPeerWrites_regs] using threshold) aligned
  by_cases done : value.toNat < 128 <;>
    simpa only [done, if_true, if_false, applyPeerWrites_observe, prepared_peers, put_peers] using run.1


/-- Input load is local after every permitted peer-write prefix. -/
theorem load_closed {p : Placement} {s : Machine} {base input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (aligned : input.toNat % 8 = 0) (loan : ∃ r ∈ inputs, Span r input 8) (pointer : (prepared base 0 s).regs.get? .x10 = some input) (pc : s.regs.get? .PC = some (sitePC base 0)) :
    ClosedReplay base (PeerSafe p base input out) s [observe base (siteAt 0) s]
      (writeAdvanced base 0 s .x5 (mappedBytes (p.view s) input 8)) := by
  apply ClosedReplay.next ?_ (.done _)
  intro writes safe
  obtain ⟨b, im, inputEq⟩ := peer_context boundary loaded writes safe
  have run := (Frame.refl p output (applyPeerWrites s writes)).load b valid im even (by
    simpa [applyPeerWrites_regs] using pc) aligned loan (by simpa [prepared_peers, applyPeerWrites_regs] using pointer)
  simpa only [applyPeerWrites_observe, inputEq, writeAdvanced_peers] using run.1


/-- Output store is local after every permitted peer-write prefix. -/
theorem store_closed {p : Placement} {s : Machine} {base input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (value : Address) (known : s.regs.get? .x6 = some value) (aligned : out.toNat % 8 = 0) (inside : Span output out 8) (pointer : (prepared base 7 s).regs.get? .x11 = some out) (pc : s.regs.get? .PC = some (sitePC base 7)) :
    ClosedReplay base (PeerSafe p base input out) s [observe base (siteAt 7) s]
      (put (patchWord (prepared base 7 s) (p.physical out) value) .PC (sequentialTarget base 7)) := by
  apply ClosedReplay.next ?_ (.done _)
  intro writes safe
  obtain ⟨b, im, _⟩ := peer_context boundary loaded writes safe
  have run := (Frame.refl p output (applyPeerWrites s writes)).store b valid im even value (by
    simpa [applyPeerWrites_regs] using pc) (by simpa [applyPeerWrites_regs] using known) aligned inside (by simpa [prepared_peers, applyPeerWrites_regs] using pointer)
  have apart : ∀ w ∈ writes, ∀ i < 8, w.1 ≠ p.physical out + BitVec.ofNat 64 i := by
    intro w member; exact (safe w member).2.2.2
  simpa only [applyPeerWrites_observe, prepared_peers, patchWord_commute_peers _ _ _ writes apart, put_peers] using run.1


theorem ClosedReplay.trans {base : Address} {safe : Address → Prop} {s t u : Machine}
    {xs ys : List Observation} (left : ClosedReplay base safe s xs t)
    (right : ClosedReplay base safe t ys u) : ClosedReplay base safe s (xs ++ ys) u := by
  induction left with
  | done _ => exact right
  | next step rest ih => exact .next step (ih right)

end Libp2p.VarintLength.RISCV64
