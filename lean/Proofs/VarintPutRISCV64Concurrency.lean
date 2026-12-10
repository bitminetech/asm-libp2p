import Proofs.VarintPutRISCV64Output

set_option linter.unusedSimpArgs false

namespace Libp2p.VarintPut.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM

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
  writeWord u h := boundary.writeWord u (stable.trans h)
  contiguousWord := boundary.contiguousWord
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
    (apart : ∀ w ∈ writes, ∀ i < imageBytes.length, p.physical (base + BitVec.ofNat 64 i) ≠ w.1) :
    ImageMapped (p.view (applyPeerWrites s writes)) base := by
  induction writes generalizing s with
  | nil => exact loaded
  | cons w rest ih =>
    have head := apart w (by simp)
    have tail : ∀ v ∈ rest, ∀ i < imageBytes.length, p.physical (base + BitVec.ofNat 64 i) ≠ v.1 := by
      intro v mem; exact apart v (by simp [mem])
    change ImageMapped (p.view (applyPeerWrites (patchByte s w.1 w.2) rest)) base
    apply ih _ ?_ tail
    intro i hi
    rw [view_patch_peer p s w.1 (base + BitVec.ofNat 64 i) w.2 (head i hi)]
    exact loaded i hi

/-- Register and PC updates commute with physical peer RAM writes. -/
theorem put_patch_commute (s : Machine) (peer : Address) (byte : BitVec 8)
    (r : LeanRV64D.Register) (v : LeanRV64D.RegisterType r) :
    put (patchByte s peer byte) r v = patchByte (put s r v) peer byte := rfl

theorem prepared_patch_commute (base : Address) (site : Fin 18) (s : Machine)
    (peer : Address) (byte : BitVec 8) :
    prepared base site (patchByte s peer byte) = patchByte (prepared base site s) peer byte := by
  simp only [prepared, put_patch_commute]

theorem writeAdvanced_patch_commute (base : Address) (site : Fin 18) (s : Machine)
    (peer : Address) (byte : BitVec 8) (r : LeanRV64D.Register) (v : LeanRV64D.RegisterType r) :
    writeAdvanced base site (patchByte s peer byte) r v =
      patchByte (writeAdvanced base site s r v) peer byte := by
  simp only [writeAdvanced, prepared_patch_commute, put_patch_commute]


/-- Replay records the proved locality of each actually retired instruction. -/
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

theorem applyPeerWrites_append (s : Machine) (a b : List (Address × BitVec 8)) :
    applyPeerWrites s (a ++ b) = applyPeerWrites (applyPeerWrites s a) b := by
  simp [applyPeerWrites, List.foldl_append]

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

theorem threshold_peer {p : Placement} {s : Machine} {base peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < imageBytes.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 4)) :
    Replay base (patchByte s peer byte) [siteAt 4]
      (patchByte (writeAdvanced base 4 s .x14 128#64) peer byte) := by
  have stable : Stable p s (patchByte s peer byte) :=
    ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩
  have image : ImageMapped (p.view (patchByte s peer byte)) base := by
    intro i hi
    rw [view_patch_peer p s peer _ byte (separate i hi)]
    exact loaded i hi
  have result := (Frame.refl p output (patchByte s peer byte)).threshold (boundary.rebase stable)
    valid image even (by simpa [patchByte] using pc)
  simpa only [writeAdvanced_patch_commute] using result.1


theorem zero_peer {p : Placement} {s : Machine} {base peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < imageBytes.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 16)) :
    Replay base (patchByte s peer byte) [siteAt 16]
      (patchByte (writeAdvanced base 16 s .x10 0#64) peer byte) := by
  have stable : Stable p s (patchByte s peer byte) :=
    ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩
  have image : ImageMapped (p.view (patchByte s peer byte)) base := by
    intro i hi
    rw [view_patch_peer p s peer _ byte (separate i hi)]
    exact loaded i hi
  have result := (Frame.refl p output (patchByte s peer byte)).zero (boundary.rebase stable)
    valid image even (by simpa [patchByte] using pc)
  simpa only [writeAdvanced_patch_commute] using result.1


theorem cursor_peer {p : Placement} {s : Machine} {base peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < imageBytes.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 3))
    (value : Address) (known : (prepared base 3 s).regs.get? .x11 = some value) :
    Replay base (patchByte s peer byte) [siteAt 3]
      (patchByte (writeAdvanced base 3 s .x13 (value + 8#64)) peer byte) := by
  have stable : Stable p s (patchByte s peer byte) :=
    ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩
  have image : ImageMapped (p.view (patchByte s peer byte)) base := by
    intro i hi
    rw [view_patch_peer p s peer _ byte (separate i hi)]
    exact loaded i hi
  have result := (Frame.refl p output (patchByte s peer byte)).cursor (boundary.rebase stable)
    valid image even (by simpa [patchByte] using pc) value (by simpa [prepared_patch_commute, patchByte] using known)
  simpa only [writeAdvanced_patch_commute] using result.1

theorem continue_byte_peer {p : Placement} {s : Machine} {base peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < imageBytes.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 6))
    (value : Address) (known : (prepared base 6 s).regs.get? .x12 = some value) :
    Replay base (patchByte s peer byte) [siteAt 6]
      (patchByte (writeAdvanced base 6 s .x10 (value ||| 128#64)) peer byte) := by
  have stable : Stable p s (patchByte s peer byte) :=
    ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩
  have image : ImageMapped (p.view (patchByte s peer byte)) base := by
    intro i hi
    rw [view_patch_peer p s peer _ byte (separate i hi)]
    exact loaded i hi
  have result := (Frame.refl p output (patchByte s peer byte)).continue_byte (boundary.rebase stable)
    valid image even (by simpa [patchByte] using pc) value (by simpa [prepared_patch_commute, patchByte] using known)
  simpa only [writeAdvanced_patch_commute] using result.1

theorem shift_peer {p : Placement} {s : Machine} {base peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < imageBytes.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 9))
    (value : Address) (known : (prepared base 9 s).regs.get? .x12 = some value) :
    Replay base (patchByte s peer byte) [siteAt 9]
      (patchByte (writeAdvanced base 9 s .x12 (value >>> 7)) peer byte) := by
  have stable : Stable p s (patchByte s peer byte) :=
    ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩
  have image : ImageMapped (p.view (patchByte s peer byte)) base := by
    intro i hi
    rw [view_patch_peer p s peer _ byte (separate i hi)]
    exact loaded i hi
  have result := (Frame.refl p output (patchByte s peer byte)).shift (boundary.rebase stable)
    valid image even (by simpa [patchByte] using pc) value (by simpa [prepared_patch_commute, patchByte] using known)
  simpa only [writeAdvanced_patch_commute] using result.1

theorem increment_continued_peer {p : Placement} {s : Machine} {base peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < imageBytes.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 8))
    (value : Address) (known : (prepared base 8 s).regs.get? .x13 = some value) :
    Replay base (patchByte s peer byte) [siteAt 8]
      (patchByte (writeAdvanced base 8 s .x13 (value + 1#64)) peer byte) := by
  have stable : Stable p s (patchByte s peer byte) :=
    ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩
  have image : ImageMapped (p.view (patchByte s peer byte)) base := by
    intro i hi
    rw [view_patch_peer p s peer _ byte (separate i hi)]
    exact loaded i hi
  have result := (Frame.refl p output (patchByte s peer byte)).increment_continued (boundary.rebase stable)
    valid image even (by simpa [patchByte] using pc) value (by simpa [prepared_patch_commute, patchByte] using known)
  simpa only [writeAdvanced_patch_commute] using result.1

theorem increment_terminal_peer {p : Placement} {s : Machine} {base peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < imageBytes.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 12))
    (value : Address) (known : (prepared base 12 s).regs.get? .x13 = some value) :
    Replay base (patchByte s peer byte) [siteAt 12]
      (patchByte (writeAdvanced base 12 s .x13 (value + 1#64)) peer byte) := by
  have stable : Stable p s (patchByte s peer byte) :=
    ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩
  have image : ImageMapped (p.view (patchByte s peer byte)) base := by
    intro i hi
    rw [view_patch_peer p s peer _ byte (separate i hi)]
    exact loaded i hi
  have result := (Frame.refl p output (patchByte s peer byte)).increment_terminal (boundary.rebase stable)
    valid image even (by simpa [patchByte] using pc) value (by simpa [prepared_patch_commute, patchByte] using known)
  simpa only [writeAdvanced_patch_commute] using result.1

theorem subtract_prefix_peer {p : Placement} {s : Machine} {base peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < imageBytes.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 14))
    (value : Address) (known : (prepared base 14 s).regs.get? .x13 = some value) :
    Replay base (patchByte s peer byte) [siteAt 14]
      (patchByte (writeAdvanced base 14 s .x13 (value - 8#64)) peer byte) := by
  have stable : Stable p s (patchByte s peer byte) :=
    ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩
  have image : ImageMapped (p.view (patchByte s peer byte)) base := by
    intro i hi
    rw [view_patch_peer p s peer _ byte (separate i hi)]
    exact loaded i hi
  have result := (Frame.refl p output (patchByte s peer byte)).subtract_prefix (boundary.rebase stable)
    valid image even (by simpa [patchByte] using pc) value (by simpa [prepared_patch_commute, patchByte] using known)
  simpa only [writeAdvanced_patch_commute] using result.1

theorem clear_first_peer {p : Placement} {s : Machine} {base peer out : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < imageBytes.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 1))
    (pointer : (prepared base 1 s).regs.get? .x11 = some out)
    (inside : Span output (out + 8#64) 8) (aligned : (out + 8#64).toNat % 8 = 0)
    (apart : ∀ i < 8, peer ≠ p.physical (out + 8#64) + BitVec.ofNat 64 i) :
    Replay base (patchByte s peer byte) [siteAt 1]
      (patchByte (put (patchWord (prepared base 1 s) (p.physical (out + 8#64)) 0)
        .PC (sequentialTarget base 1)) peer byte) := by
  have stable : Stable p s (patchByte s peer byte) :=
    ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩
  have image : ImageMapped (p.view (patchByte s peer byte)) base := by
    intro i hi
    rw [view_patch_peer p s peer _ byte (separate i hi)]
    exact loaded i hi
  have result := (Frame.refl p output (patchByte s peer byte)).clear_first (boundary.rebase stable)
    valid image even (by simpa [patchByte] using pc) (by simpa [prepared_patch_commute, patchByte] using pointer)
    inside aligned
  simpa only [prepared_patch_commute, patchWord_commute_peer _ _ _ _ _ apart, put_patch_commute] using result.1

theorem clear_second_peer {p : Placement} {s : Machine} {base peer out : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < imageBytes.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 2))
    (pointer : (prepared base 2 s).regs.get? .x11 = some out)
    (inside : Span output (out + 16#64) 8) (aligned : (out + 16#64).toNat % 8 = 0)
    (apart : ∀ i < 8, peer ≠ p.physical (out + 16#64) + BitVec.ofNat 64 i) :
    Replay base (patchByte s peer byte) [siteAt 2]
      (patchByte (put (patchWord (prepared base 2 s) (p.physical (out + 16#64)) 0)
        .PC (sequentialTarget base 2)) peer byte) := by
  have stable : Stable p s (patchByte s peer byte) :=
    ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩
  have image : ImageMapped (p.view (patchByte s peer byte)) base := by
    intro i hi
    rw [view_patch_peer p s peer _ byte (separate i hi)]
    exact loaded i hi
  have result := (Frame.refl p output (patchByte s peer byte)).clear_second (boundary.rebase stable)
    valid image even (by simpa [patchByte] using pc) (by simpa [prepared_patch_commute, patchByte] using pointer)
    inside aligned
  simpa only [prepared_patch_commute, patchWord_commute_peer _ _ _ _ _ apart, put_patch_commute] using result.1

theorem load_peer {p : Placement} {s : Machine} {base peer address : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < imageBytes.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (aligned : address.toNat % 8 = 0) (loan : ∃ r ∈ inputs, Span r address 8)
    (pointer : (prepared base 0 s).regs.get? .x10 = some address)
    (inputApart : ∀ i < 8, p.physical (address + BitVec.ofNat 64 i) ≠ peer)
    (pc : s.regs.get? .PC = some (sitePC base 0)) :
    Replay base (patchByte s peer byte) [siteAt 0]
      (patchByte (writeAdvanced base 0 s .x12 (mappedBytes (p.view (prepared base 0 s)) address 8)) peer byte) := by
  have stable : Stable p s (patchByte s peer byte) :=
    ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩
  have image : ImageMapped (p.view (patchByte s peer byte)) base := by
    intro i hi
    rw [view_patch_peer p s peer _ byte (separate i hi)]
    exact loaded i hi
  have result := (Frame.refl p output (patchByte s peer byte)).load_input (boundary.rebase stable)
    valid image even (by simpa [patchByte] using pc)
    (by simpa [prepared_patch_commute, patchByte] using pointer) loan aligned
  simpa only [prepared_patch_commute, mappedBytes_patch_peer p (prepared base 0 s) peer address byte 8 inputApart,
    writeAdvanced_patch_commute] using result.1

theorem return_peer {p : Placement} {s : Machine} {base peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < imageBytes.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (target : Address) (link : s.regs.get? .x1 = some target) (aligned : Sail.BitVec.access target 0 = 0#1) (pc : s.regs.get? .PC = some (sitePC base 17)) :
    Replay base (patchByte s peer byte) [siteAt 17]
      (patchByte (put (put (prepared base 17 s) .nextPC target) .PC target) peer byte) := by
  have stable : Stable p s (patchByte s peer byte) :=
    ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩
  have image : ImageMapped (p.view (patchByte s peer byte)) base := by
    intro i hi
    rw [view_patch_peer p s peer _ byte (separate i hi)]
    exact loaded i hi
  have result := (Frame.refl p output (patchByte s peer byte)).return_ (boundary.rebase stable)
    valid image even target (by simpa [patchByte] using pc) (by simpa [patchByte] using link) aligned
  simpa only [prepared_patch_commute, put_patch_commute] using result.1



theorem subtract_peer {p : Placement} {s : Machine} {base peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < imageBytes.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 13))
    (cursor out : Address) (atCursor : (prepared base 13 s).regs.get? .x13 = some cursor)
    (atOut : (prepared base 13 s).regs.get? .x11 = some out) :
    Replay base (patchByte s peer byte) [siteAt 13]
      (patchByte (writeAdvanced base 13 s .x13 (cursor - out)) peer byte) := by
  have stable : Stable p s (patchByte s peer byte) :=
    ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩
  have image : ImageMapped (p.view (patchByte s peer byte)) base := by
    intro i hi
    rw [view_patch_peer p s peer _ byte (separate i hi)]
    exact loaded i hi
  have result := (Frame.refl p output (patchByte s peer byte)).subtract (boundary.rebase stable)
    valid image even (by simpa [patchByte] using pc) cursor out
    (by simpa [prepared_patch_commute, patchByte] using atCursor)
    (by simpa [prepared_patch_commute, patchByte] using atOut)
  simpa only [writeAdvanced_patch_commute] using result.1

theorem branch_peer {p : Placement} {s : Machine} {base peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < imageBytes.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 5)) (value : Address)
    (known : (prepared base 5 s).regs.get? .x12 = some value)
    (threshold : (prepared base 5 s).regs.get? .x14 = some 128#64) :
    Replay base (patchByte s peer byte) [siteAt 5]
      (patchByte (put (if value.toNat < 128 then put (prepared base 5 s) .nextPC (sitePC base 11) else prepared base 5 s)
        .PC (if value.toNat < 128 then sitePC base 11 else sequentialTarget base 5)) peer byte) := by
  have stable : Stable p s (patchByte s peer byte) :=
    ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩
  have image : ImageMapped (p.view (patchByte s peer byte)) base := by
    intro i hi
    rw [view_patch_peer p s peer _ byte (separate i hi)]
    exact loaded i hi
  have result := (Frame.refl p output (patchByte s peer byte)).branch (boundary.rebase stable)
    valid image even (by simpa [patchByte] using pc) value
    (by simpa [prepared_patch_commute, patchByte] using known)
    (by simpa [prepared_patch_commute, patchByte] using threshold)
  by_cases done : value.toNat < 128 <;>
    simpa only [done, if_true, if_false, prepared_patch_commute, put_patch_commute] using result.1

theorem jump_peer {p : Placement} {s : Machine} {base peer : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < imageBytes.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 10)) :
    Replay base (patchByte s peer byte) [siteAt 10]
      (patchByte (put (put (prepared base 10 s) .nextPC (sitePC base 5)) .PC (sitePC base 5)) peer byte) := by
  have stable : Stable p s (patchByte s peer byte) :=
    ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩
  have image : ImageMapped (p.view (patchByte s peer byte)) base := by
    intro i hi
    rw [view_patch_peer p s peer _ byte (separate i hi)]
    exact loaded i hi
  have result := (Frame.refl p output (patchByte s peer byte)).loop_jump (boundary.rebase stable)
    valid image even (by simpa [patchByte] using pc)
  simpa only [prepared_patch_commute, put_patch_commute] using result.1

theorem store_continued_peer {p : Placement} {s : Machine} {base peer out value : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < imageBytes.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 7))
    (pointer : (prepared base 7 s).regs.get? .x13 = some out)
    (known : (prepared base 7 s).regs.get? .x10 = some value)
    (inside : output.Contains out) (apart : peer ≠ p.physical out) :
    Replay base (patchByte s peer byte) [siteAt 7]
      (patchByte (put (patchByte (prepared base 7 s) (p.physical out) (value.truncate 8))
        .PC (sequentialTarget base 7)) peer byte) := by
  have stable : Stable p s (patchByte s peer byte) :=
    ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩
  have image : ImageMapped (p.view (patchByte s peer byte)) base := by
    intro i hi
    rw [view_patch_peer p s peer _ byte (separate i hi)]
    exact loaded i hi
  have reg : (prepared base 7 (patchByte s peer byte)).regs.get? .x10 = some value := by
    simpa [prepared_patch_commute, patchByte] using known
  have result := (Frame.refl p output (patchByte s peer byte)).store_continued (boundary.rebase stable)
    valid image even (by simpa [patchByte] using pc) (by simpa [prepared_patch_commute, patchByte] using pointer)
    (read_x10 _ _ reg) inside
  simpa only [prepared_patch_commute, patchByte_commute _ _ _ _ _ apart, put_patch_commute] using result.1

theorem store_terminal_peer {p : Placement} {s : Machine} {base peer out value : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < imageBytes.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 11))
    (pointer : (prepared base 11 s).regs.get? .x13 = some out)
    (known : (prepared base 11 s).regs.get? .x12 = some value)
    (inside : output.Contains out) (apart : peer ≠ p.physical out) :
    Replay base (patchByte s peer byte) [siteAt 11]
      (patchByte (put (patchByte (prepared base 11 s) (p.physical out) (value.truncate 8))
        .PC (sequentialTarget base 11)) peer byte) := by
  have stable : Stable p s (patchByte s peer byte) :=
    ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩
  have image : ImageMapped (p.view (patchByte s peer byte)) base := by
    intro i hi
    rw [view_patch_peer p s peer _ byte (separate i hi)]
    exact loaded i hi
  have reg : (prepared base 11 (patchByte s peer byte)).regs.get? .x12 = some value := by
    simpa [prepared_patch_commute, patchByte] using known
  have result := (Frame.refl p output (patchByte s peer byte)).store_terminal (boundary.rebase stable)
    valid image even (by simpa [patchByte] using pc) (by simpa [prepared_patch_commute, patchByte] using pointer)
    (read_x12 _ _ reg) inside
  simpa only [prepared_patch_commute, patchByte_commute _ _ _ _ _ apart, put_patch_commute] using result.1

theorem store_length_peer {p : Placement} {s : Machine} {base peer out value : Address} {byte : BitVec 8}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (ordinary : p.ordinary peer) (separate : ∀ i < imageBytes.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 15))
    (pointer : (prepared base 15 s).regs.get? .x11 = some out)
    (known : (prepared base 15 s).regs.get? .x13 = some value)
    (inside : Span output out 8) (aligned : out.toNat % 8 = 0)
    (apart : ∀ i < 8, peer ≠ p.physical out + BitVec.ofNat 64 i) :
    Replay base (patchByte s peer byte) [siteAt 15]
      (patchByte (put (patchWord (prepared base 15 s) (p.physical out) value)
        .PC (sequentialTarget base 15)) peer byte) := by
  have stable : Stable p s (patchByte s peer byte) :=
    ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert ordinary byte⟩
  have image : ImageMapped (p.view (patchByte s peer byte)) base := by
    intro i hi
    rw [view_patch_peer p s peer _ byte (separate i hi)]
    exact loaded i hi
  have result := (Frame.refl p output (patchByte s peer byte)).store_length (boundary.rebase stable)
    valid image even (by simpa [patchByte] using pc)
    (by simpa [prepared_patch_commute, patchByte] using pointer)
    (by simpa [prepared_patch_commute, patchByte] using known) inside aligned
  simpa only [prepared_patch_commute, patchWord_commute_peer _ _ _ _ _ apart, put_patch_commute] using result.1

/-- Peer writes affect RAM only, so register observations are unchanged. -/
theorem applyPeerWrites_regs (s : Machine) (writes : List (Address × BitVec 8)) :
    (applyPeerWrites s writes).regs = s.regs := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih => exact ih (patchByte s w.1 w.2)

theorem writeAdvanced_peers (base : Address) (site : Fin 18) (s : Machine)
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

theorem prepared_peers (base : Address) (site : Fin 18) (s : Machine)
    (writes : List (Address × BitVec 8)) :
    prepared base site (applyPeerWrites s writes) = applyPeerWrites (prepared base site s) writes := by
  simp only [prepared, put_peers]

/-- The caller permits ordinary peer writes disjoint from code, input and output. -/
def PeerSafe (p : Placement) (base input out peer : Address) : Prop :=
  p.ordinary peer ∧
  (∀ i < imageBytes.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer) ∧
  (∀ i < 8, p.physical (input + BitVec.ofNat 64 i) ≠ peer) ∧
  (∀ i < 24, peer ≠ p.physical (out + BitVec.ofNat 64 i))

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

theorem threshold_closed {p : Placement} {s : Machine} {base input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 4)) :
    ClosedReplay base (PeerSafe p base input out) s [siteAt 4]
      (writeAdvanced base 4 s .x14 128#64) := by
  apply ClosedReplay.next ?_ (.done _)
  intro writes safe
  obtain ⟨b, im, _⟩ := peer_context boundary loaded writes safe
  have run := (Frame.refl p output (applyPeerWrites s writes)).threshold b valid im even (by
    simpa [applyPeerWrites_regs] using pc)
  simpa only [writeAdvanced_peers] using run.1

theorem zero_closed {p : Placement} {s : Machine} {base input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 16)) :
    ClosedReplay base (PeerSafe p base input out) s [siteAt 16]
      (writeAdvanced base 16 s .x10 0#64) := by
  apply ClosedReplay.next ?_ (.done _)
  intro writes safe
  obtain ⟨b, im, _⟩ := peer_context boundary loaded writes safe
  have run := (Frame.refl p output (applyPeerWrites s writes)).zero b valid im even (by
    simpa [applyPeerWrites_regs] using pc)
  simpa only [writeAdvanced_peers] using run.1

theorem cursor_closed {p : Placement} {s : Machine} {base input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 3))
    (value : Address) (known : (prepared base 3 s).regs.get? .x11 = some value) :
    ClosedReplay base (PeerSafe p base input out) s [siteAt 3]
      (writeAdvanced base 3 s .x13 (value + 8#64)) := by
  apply ClosedReplay.next ?_ (.done _)
  intro writes safe
  obtain ⟨b, im, _⟩ := peer_context boundary loaded writes safe
  have run := (Frame.refl p output (applyPeerWrites s writes)).cursor b valid im even
    (by simpa [applyPeerWrites_regs] using pc) value
    (by simpa [prepared_peers, applyPeerWrites_regs] using known)
  simpa only [writeAdvanced_peers] using run.1

theorem continue_byte_closed {p : Placement} {s : Machine} {base input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 6))
    (value : Address) (known : (prepared base 6 s).regs.get? .x12 = some value) :
    ClosedReplay base (PeerSafe p base input out) s [siteAt 6]
      (writeAdvanced base 6 s .x10 (value ||| 128#64)) := by
  apply ClosedReplay.next ?_ (.done _)
  intro writes safe
  obtain ⟨b, im, _⟩ := peer_context boundary loaded writes safe
  have run := (Frame.refl p output (applyPeerWrites s writes)).continue_byte b valid im even
    (by simpa [applyPeerWrites_regs] using pc) value
    (by simpa [prepared_peers, applyPeerWrites_regs] using known)
  simpa only [writeAdvanced_peers] using run.1

theorem shift_closed {p : Placement} {s : Machine} {base input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 9))
    (value : Address) (known : (prepared base 9 s).regs.get? .x12 = some value) :
    ClosedReplay base (PeerSafe p base input out) s [siteAt 9]
      (writeAdvanced base 9 s .x12 (value >>> 7)) := by
  apply ClosedReplay.next ?_ (.done _)
  intro writes safe
  obtain ⟨b, im, _⟩ := peer_context boundary loaded writes safe
  have run := (Frame.refl p output (applyPeerWrites s writes)).shift b valid im even
    (by simpa [applyPeerWrites_regs] using pc) value
    (by simpa [prepared_peers, applyPeerWrites_regs] using known)
  simpa only [writeAdvanced_peers] using run.1

theorem increment_continued_closed {p : Placement} {s : Machine} {base input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 8))
    (value : Address) (known : (prepared base 8 s).regs.get? .x13 = some value) :
    ClosedReplay base (PeerSafe p base input out) s [siteAt 8]
      (writeAdvanced base 8 s .x13 (value + 1#64)) := by
  apply ClosedReplay.next ?_ (.done _)
  intro writes safe
  obtain ⟨b, im, _⟩ := peer_context boundary loaded writes safe
  have run := (Frame.refl p output (applyPeerWrites s writes)).increment_continued b valid im even
    (by simpa [applyPeerWrites_regs] using pc) value
    (by simpa [prepared_peers, applyPeerWrites_regs] using known)
  simpa only [writeAdvanced_peers] using run.1

theorem increment_terminal_closed {p : Placement} {s : Machine} {base input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 12))
    (value : Address) (known : (prepared base 12 s).regs.get? .x13 = some value) :
    ClosedReplay base (PeerSafe p base input out) s [siteAt 12]
      (writeAdvanced base 12 s .x13 (value + 1#64)) := by
  apply ClosedReplay.next ?_ (.done _)
  intro writes safe
  obtain ⟨b, im, _⟩ := peer_context boundary loaded writes safe
  have run := (Frame.refl p output (applyPeerWrites s writes)).increment_terminal b valid im even
    (by simpa [applyPeerWrites_regs] using pc) value
    (by simpa [prepared_peers, applyPeerWrites_regs] using known)
  simpa only [writeAdvanced_peers] using run.1

theorem subtract_prefix_closed {p : Placement} {s : Machine} {base input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 14))
    (value : Address) (known : (prepared base 14 s).regs.get? .x13 = some value) :
    ClosedReplay base (PeerSafe p base input out) s [siteAt 14]
      (writeAdvanced base 14 s .x13 (value - 8#64)) := by
  apply ClosedReplay.next ?_ (.done _)
  intro writes safe
  obtain ⟨b, im, _⟩ := peer_context boundary loaded writes safe
  have run := (Frame.refl p output (applyPeerWrites s writes)).subtract_prefix b valid im even
    (by simpa [applyPeerWrites_regs] using pc) value
    (by simpa [prepared_peers, applyPeerWrites_regs] using known)
  simpa only [writeAdvanced_peers] using run.1

theorem patchByte_commute_peers (s : Machine) (physical : Address) (value : BitVec 8)
    (writes : List (Address × BitVec 8))
    (apart : ∀ w ∈ writes, w.1 ≠ physical) :
    patchByte (applyPeerWrites s writes) physical value = applyPeerWrites (patchByte s physical value) writes := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    have head := apart w (by simp)
    have tail : ∀ v ∈ rest, v.1 ≠ physical := by intro v hv; exact apart v (by simp [hv])
    change patchByte (applyPeerWrites (patchByte s w.1 w.2) rest) physical value =
      applyPeerWrites (patchByte (patchByte s physical value) w.1 w.2) rest
    rw [ih _ tail, patchByte_commute s w.1 physical w.2 value head]

theorem store_continued_closed {p : Placement} {s : Machine} {base input out cursor value : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 7))
    (pointer : (prepared base 7 s).regs.get? .x13 = some cursor)
    (known : (prepared base 7 s).regs.get? .x10 = some value)
    (inside : output.Contains cursor) (slot : ∃ i, i < 24 ∧ cursor = out + BitVec.ofNat 64 i) :
    ClosedReplay base (PeerSafe p base input out) s [siteAt 7]
      (put (patchByte (prepared base 7 s) (p.physical cursor) (value.truncate 8))
        .PC (sequentialTarget base 7)) := by
  apply ClosedReplay.next ?_ (.done _)
  intro writes safe
  obtain ⟨b, im, _⟩ := peer_context boundary loaded writes safe
  have reg : (prepared base 7 (applyPeerWrites s writes)).regs.get? .x10 = some value := by
    simpa [prepared_peers, applyPeerWrites_regs] using known
  have run := (Frame.refl p output (applyPeerWrites s writes)).store_continued b valid im even
    (by simpa [applyPeerWrites_regs] using pc)
    (by simpa [prepared_peers, applyPeerWrites_regs] using pointer) (read_x10 _ _ reg) inside
  have apart : ∀ w ∈ writes, w.1 ≠ p.physical cursor := by
    obtain ⟨i, hi, eq⟩ := slot
    intro w hw
    rw [eq]
    exact (safe w hw).2.2.2 i hi
  simpa only [prepared_peers, patchByte_commute_peers _ _ _ _ apart, put_peers] using run.1

theorem store_terminal_closed {p : Placement} {s : Machine} {base input out cursor value : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 11))
    (pointer : (prepared base 11 s).regs.get? .x13 = some cursor)
    (known : (prepared base 11 s).regs.get? .x12 = some value)
    (inside : output.Contains cursor) (slot : ∃ i, i < 24 ∧ cursor = out + BitVec.ofNat 64 i) :
    ClosedReplay base (PeerSafe p base input out) s [siteAt 11]
      (put (patchByte (prepared base 11 s) (p.physical cursor) (value.truncate 8))
        .PC (sequentialTarget base 11)) := by
  apply ClosedReplay.next ?_ (.done _)
  intro writes safe
  obtain ⟨b, im, _⟩ := peer_context boundary loaded writes safe
  have reg : (prepared base 11 (applyPeerWrites s writes)).regs.get? .x12 = some value := by
    simpa [prepared_peers, applyPeerWrites_regs] using known
  have run := (Frame.refl p output (applyPeerWrites s writes)).store_terminal b valid im even
    (by simpa [applyPeerWrites_regs] using pc)
    (by simpa [prepared_peers, applyPeerWrites_regs] using pointer) (read_x12 _ _ reg) inside
  have apart : ∀ w ∈ writes, w.1 ≠ p.physical cursor := by
    obtain ⟨i, hi, eq⟩ := slot
    intro w hw
    rw [eq]
    exact (safe w hw).2.2.2 i hi
  simpa only [prepared_peers, patchByte_commute_peers _ _ _ _ apart, put_peers] using run.1

theorem peer_word_apart {p : Placement} {s : Machine} {base input out address : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (inside : Span output address 8)
    (slots : ∀ i, i < 8 → ∃ j, j < 24 ∧ address + BitVec.ofNat 64 i = out + BitVec.ofNat 64 j)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base input out w.1) :
    ∀ w ∈ writes, ∀ i < 8, w.1 ≠ p.physical address + BitVec.ofNat 64 i := by
  intro w hw i hi
  rw [← boundary.contiguousWord address inside i hi]
  obtain ⟨j, hj, eq⟩ := slots i hi
  rw [eq]
  exact (safe w hw).2.2.2 j hj

theorem store_length_closed {p : Placement} {s : Machine} {base input out value : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 15))
    (pointer : (prepared base 15 s).regs.get? .x11 = some out)
    (known : (prepared base 15 s).regs.get? .x13 = some value)
    (inside : Span output out 8) (aligned : out.toNat % 8 = 0) :
    ClosedReplay base (PeerSafe p base input out) s [siteAt 15]
      (put (patchWord (prepared base 15 s) (p.physical out) value) .PC (sequentialTarget base 15)) := by
  apply ClosedReplay.next ?_ (.done _)
  intro writes safe
  obtain ⟨b, im, _⟩ := peer_context boundary loaded writes safe
  have run := (Frame.refl p output (applyPeerWrites s writes)).store_length b valid im even
    (by simpa [applyPeerWrites_regs] using pc)
    (by simpa [prepared_peers, applyPeerWrites_regs] using pointer)
    (by simpa [prepared_peers, applyPeerWrites_regs] using known) inside aligned
  have apart := peer_word_apart boundary inside (by intro i hi; exact ⟨i, by omega, rfl⟩) writes safe
  simpa only [prepared_peers, patchWord_commute_peers _ _ _ _ apart, put_peers] using run.1

theorem clear_first_closed {p : Placement} {s : Machine} {base input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 1))
    (pointer : (prepared base 1 s).regs.get? .x11 = some out)
    (inside : Span output (out + 8#64) 8) (aligned : (out + 8#64).toNat % 8 = 0) :
    ClosedReplay base (PeerSafe p base input out) s [siteAt 1]
      (put (patchWord (prepared base 1 s) (p.physical (out + 8#64)) 0)
        .PC (sequentialTarget base 1)) := by
  apply ClosedReplay.next ?_ (.done _)
  intro writes safe
  obtain ⟨b, im, _⟩ := peer_context boundary loaded writes safe
  have run := (Frame.refl p output (applyPeerWrites s writes)).clear_first b valid im even
    (by simpa [applyPeerWrites_regs] using pc)
    (by simpa [prepared_peers, applyPeerWrites_regs] using pointer) inside aligned
  have apart := peer_word_apart boundary inside (by
    intro i hi
    refine ⟨8 + i, by omega, ?_⟩
    simp [BitVec.ofNat_add, BitVec.add_assoc]) writes safe
  simpa only [prepared_peers, patchWord_commute_peers _ _ _ _ apart, put_peers] using run.1

theorem clear_second_closed {p : Placement} {s : Machine} {base input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 2))
    (pointer : (prepared base 2 s).regs.get? .x11 = some out)
    (inside : Span output (out + 16#64) 8) (aligned : (out + 16#64).toNat % 8 = 0) :
    ClosedReplay base (PeerSafe p base input out) s [siteAt 2]
      (put (patchWord (prepared base 2 s) (p.physical (out + 16#64)) 0)
        .PC (sequentialTarget base 2)) := by
  apply ClosedReplay.next ?_ (.done _)
  intro writes safe
  obtain ⟨b, im, _⟩ := peer_context boundary loaded writes safe
  have run := (Frame.refl p output (applyPeerWrites s writes)).clear_second b valid im even
    (by simpa [applyPeerWrites_regs] using pc)
    (by simpa [prepared_peers, applyPeerWrites_regs] using pointer) inside aligned
  have apart := peer_word_apart boundary inside (by
    intro i hi
    refine ⟨16 + i, by omega, ?_⟩
    simp [BitVec.ofNat_add, BitVec.add_assoc]) writes safe
  simpa only [prepared_peers, patchWord_commute_peers _ _ _ _ apart, put_peers] using run.1

theorem subtract_closed {p : Placement} {s : Machine} {base input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 13))
    (cursor value : Address) (atCursor : (prepared base 13 s).regs.get? .x13 = some cursor)
    (atOut : (prepared base 13 s).regs.get? .x11 = some value) :
    ClosedReplay base (PeerSafe p base input out) s [siteAt 13]
      (writeAdvanced base 13 s .x13 (cursor - value)) := by
  apply ClosedReplay.next ?_ (.done _)
  intro writes safe
  obtain ⟨b, im, _⟩ := peer_context boundary loaded writes safe
  have run := (Frame.refl p output (applyPeerWrites s writes)).subtract b valid im even
    (by simpa [applyPeerWrites_regs] using pc) cursor value
    (by simpa [prepared_peers, applyPeerWrites_regs] using atCursor)
    (by simpa [prepared_peers, applyPeerWrites_regs] using atOut)
  simpa only [writeAdvanced_peers] using run.1

theorem jump_closed {p : Placement} {s : Machine} {base input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 10)) :
    ClosedReplay base (PeerSafe p base input out) s [siteAt 10]
      (put (put (prepared base 10 s) .nextPC (sitePC base 5)) .PC (sitePC base 5)) := by
  apply ClosedReplay.next ?_ (.done _)
  intro writes safe
  obtain ⟨b, im, _⟩ := peer_context boundary loaded writes safe
  have run := (Frame.refl p output (applyPeerWrites s writes)).loop_jump b valid im even
    (by simpa [applyPeerWrites_regs] using pc)
  simpa only [prepared_peers, put_peers] using run.1

theorem return_closed {p : Placement} {s : Machine} {base input out target : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 17))
    (link : s.regs.get? .x1 = some target) (aligned : Sail.BitVec.access target 0 = 0#1) :
    ClosedReplay base (PeerSafe p base input out) s [siteAt 17]
      (put (put (prepared base 17 s) .nextPC target) .PC target) := by
  apply ClosedReplay.next ?_ (.done _)
  intro writes safe
  obtain ⟨b, im, _⟩ := peer_context boundary loaded writes safe
  have run := (Frame.refl p output (applyPeerWrites s writes)).return_ b valid im even target
    (by simpa [applyPeerWrites_regs] using pc) (by simpa [applyPeerWrites_regs] using link) aligned
  simpa only [prepared_peers, put_peers] using run.1

theorem branch_closed {p : Placement} {s : Machine} {base input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 5)) (value : Address)
    (known : (prepared base 5 s).regs.get? .x12 = some value)
    (threshold : (prepared base 5 s).regs.get? .x14 = some 128#64) :
    ClosedReplay base (PeerSafe p base input out) s [siteAt 5]
      (put (if value.toNat < 128 then put (prepared base 5 s) .nextPC (sitePC base 11) else prepared base 5 s)
        .PC (if value.toNat < 128 then sitePC base 11 else sequentialTarget base 5)) := by
  apply ClosedReplay.next ?_ (.done _)
  intro writes safe
  obtain ⟨b, im, _⟩ := peer_context boundary loaded writes safe
  have run := (Frame.refl p output (applyPeerWrites s writes)).branch b valid im even
    (by simpa [applyPeerWrites_regs] using pc) value
    (by simpa [prepared_peers, applyPeerWrites_regs] using known)
    (by simpa [prepared_peers, applyPeerWrites_regs] using threshold)
  by_cases done : value.toNat < 128 <;>
    simpa only [done, if_true, if_false, prepared_peers, put_peers] using run.1

theorem load_closed {p : Placement} {s : Machine} {base input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 0))
    (pointer : (prepared base 0 s).regs.get? .x10 = some input)
    (loan : ∃ r ∈ inputs, Span r input 8) (aligned : input.toNat % 8 = 0) :
    ClosedReplay base (PeerSafe p base input out) s [siteAt 0]
      (writeAdvanced base 0 s .x12 (mappedBytes (p.view (prepared base 0 s)) input 8)) := by
  apply ClosedReplay.next ?_ (.done _)
  intro writes safe
  obtain ⟨b, im, _⟩ := peer_context boundary loaded writes safe
  have run := (Frame.refl p output (applyPeerWrites s writes)).load_input b valid im even
    (by simpa [applyPeerWrites_regs] using pc)
    (by simpa [prepared_peers, applyPeerWrites_regs] using pointer) loan aligned
  have inputApart : ∀ w ∈ writes, ∀ i < 8, p.physical (input + BitVec.ofNat 64 i) ≠ w.1 := by
    intro w hw; exact (safe w hw).2.2.1
  have same := mappedBytes_peers p (prepared base 0 s) input 8 writes inputApart
  simpa only [prepared_peers, same, writeAdvanced_peers] using run.1

end Libp2p.VarintPut.RISCV64
