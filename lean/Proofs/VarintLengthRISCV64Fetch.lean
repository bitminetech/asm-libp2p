import Proofs.VarintLengthRISCV64

namespace Libp2p.VarintLength.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


private def lowBits : Encoding → BitVec 16
  | .compressed bits => bits
  | .base bits => bits.setWidth 16

theorem address_offset (base : Address) (offset delta : Nat) :
    base + BitVec.ofNat 64 offset + BitVec.ofNat 64 delta =
      base + BitVec.ofNat 64 (offset + delta) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem region_contains_offset (region : Region) (valid : region.Valid) (i : Nat)
    (inside : i < region.size) : region.Contains (region.base + BitVec.ofNat 64 i) := by
  change region.base.toNat + region.size ≤ 2 ^ 64 at valid
  have atByte : region.base.toNat + i < 2 ^ 64 := by omega
  have offset : i < 2 ^ 64 := by omega
  have address : (region.base + BitVec.ofNat 64 i).toNat = region.base.toNat + i := by
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt offset, Nat.mod_eq_of_lt atByte]
  change region.base.toNat ≤ _ ∧ _ < region.base.toNat + region.size
  rw [address]
  omega

theorem code_span (base : Address) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (offset width : Nat) (bound : offset + width ≤ executableExtent) :
    Span ⟨base, executableExtent⟩ (base + BitVec.ofNat 64 offset) width := by
  intro i inside
  rw [address_offset]
  exact region_contains_offset _ valid _ (show offset + i < executableExtent by omega)

theorem site_bounds {site : Site} (listed : site ∈ sites) :
    site.offset + 4 ≤ executableExtent ∧ site.offset % 2 = 0 ∧
      site.offset + 2 ≤ image.length := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem lower_linked {site : Site} (listed : site ∈ sites) :
    BitVec.append image[site.offset + 1]! image[site.offset]! = lowBits site.encoding := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem upper_linked {site : Site} (listed : site ∈ sites) {word : BitVec 32}
    (baseForm : site.encoding = .base word) :
    site.offset + 4 ≤ image.length ∧
      BitVec.append (BitVec.append image[site.offset + 3]! image[site.offset + 2]!)
        (lowBits site.encoding) = word := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases baseForm <;> decide +kernel

theorem aligned_offset (base : Address) (baseEven : base.toNat % 2 = 0)
    (offset : Nat) (offsetEven : offset % 2 = 0) :
    Sail.BitVec.access (base + BitVec.ofNat 64 offset) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), baseEven, offsetEven]

private theorem fetched_width {site : Site} (listed : site ∈ sites) (upper : BitVec 16)
    (word : ∀ bits, site.encoding = .base bits → BitVec.append upper (lowBits site.encoding) = bits) :
    (if isRVC (lowBits site.encoding) then .F_RVC (lowBits site.encoding)
      else .F_Base (BitVec.append upper (lowBits site.encoding))) = site.encoding.fetchResult := by
  cases shape : site.encoding with
  | compressed bits =>
    have kind : isRVC bits = true := by
      simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases shape <;> decide +kernel
    simp [Encoding.fetchResult, lowBits, kind]
  | base bits =>
    have kind : isRVC (bits.setWidth 16) = false := by
      simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases shape <;> decide +kernel
    have full := word bits shape
    rw [shape] at full
    simp [Encoding.fetchResult, lowBits, kind, lowBits] at full ⊢
    exact full

private theorem fetch_packet {mapping : LinuxMapping} (s : Machine) (address : Address)
    (half : BitVec 16) (atPC : s.regs.get? .PC = some address)
    (aligned : Sail.BitVec.access address 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (word : OrdinaryRead mapping s address 4 (.InstructionFetch ()))
    (low : OrdinaryRead mapping s address 2 (.InstructionFetch ()))
    (upper : OrdinaryRead mapping s (address + 2#64) 2 (.InstructionFetch ()))
    (encodedHalf : mappedBytes mapping address 2 = half) :
    (fetch ()).run s = .ok
      (if isRVC half then .F_RVC half else .F_Base (BitVec.append (mappedBytes mapping (address + 2#64) 2) half)) s := by
  have wordFetch := fetch_bytes_from_RAM address word
  have lowFetch := fetch_bytes_from_RAM address low
  have upperFetch := fetch_bytes_from_RAM address upper
  rw [mappedBytes_four, encodedHalf] at wordFetch
  rw [encodedHalf] at lowFetch
  exact fetch_from_granules s address half (mappedBytes mapping (address + 2#64) 2)
    atPC aligned compressed (fun _ => wordFetch) (fun _ => lowFetch) (fun _ _ => upperFetch)

set_option maxHeartbeats 2000000 in
/-- Construct the exact live Sail fetch from the reviewed bytes and the ordinary
RAM grants. The upper half of a four-byte compressed fetch is not assumed to
contain any particular bits, including when it follows the return instruction. -/
theorem fetch_site {mapping : LinuxMapping} {s : Machine} {base : Address}
    (image : ImageMapped mapping base)
    (baseEven : base.toNat % 2 = 0) (profile : DecodeProfile s)
    {site : Site} (listed : site ∈ sites) (atPC : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (word : OrdinaryRead mapping s (base + BitVec.ofNat 64 site.offset) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (base + BitVec.ofNat 64 site.offset) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (base + BitVec.ofNat 64 site.offset + 2#64) 2 (.InstructionFetch ())) :
    (fetch ()).run s = .ok (site.encoding.fetchResult) s := by
  let address := base + BitVec.ofNat 64 site.offset
  let upper := mappedBytes mapping (address + 2#64) 2
  obtain ⟨_, offsetEven, lowBound⟩ := site_bounds listed
  have compressed := profile.compressed
  have aligned := aligned_offset base baseEven site.offset offsetEven
  have low : mappedBytes mapping address 2 = lowBits site.encoding := by
    rw [mappedBytes_two]
    change BitVec.append (mapping.byteAt (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 1))
      (mapping.byteAt (base + BitVec.ofNat 64 site.offset)) = lowBits site.encoding
    rw [address_offset, image _ (by omega), image _ (by omega)]
    exact lower_linked listed
  have full (bits : BitVec 32) (shape : site.encoding = .base bits) :
      BitVec.append upper (lowBits site.encoding) = bits := by
    obtain ⟨bound, value⟩ := upper_linked listed shape
    unfold upper
    rw [mappedBytes_two]
    change BitVec.append
      (BitVec.append
        (mapping.byteAt (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 2 + BitVec.ofNat 64 1))
        (mapping.byteAt (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 2)))
      (lowBits site.encoding) = bits
    simp only [address_offset]
    rw [image (site.offset + 3) (by omega), image (site.offset + 2) (by omega)]
    exact value
  have fetched := fetch_packet s address (lowBits site.encoding) atPC aligned compressed
    word lower higher low
  have decoded := fetched_width listed upper full
  change (fetch ()).run s =
    .ok (if isRVC (lowBits site.encoding) then .F_RVC (lowBits site.encoding)
      else .F_Base (BitVec.append upper (lowBits site.encoding))) s at fetched
  rw [decoded] at fetched
  exact fetched

/-- A granted mapped fetch and successful scalar handler form one observed replay step. -/
theorem fetched_step {mapping : LinuxMapping} {before written : Machine} {base : Address}
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0) (profile : DecodeProfile before)
    {site : Site} (listed : site ∈ sites)
    (atPC : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (word : OrdinaryRead mapping before (base + BitVec.ofNat 64 site.offset) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping before (base + BitVec.ofNat 64 site.offset) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping before (base + BitVec.ofNat 64 site.offset + 2#64) 2 (.InstructionFetch ()))
    (handler : (executeScalar site.scalar).run
      (put before .nextPC (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) written)
    (target : Address) (next : written.regs.get? .nextPC = some target) :
    Replay base before [observe base site before] (put written .PC target) := by
  refine .next site listed atPC (fetch_site image even profile listed atPC word lower higher)
    (decoded_at before profile listed) ?_ (.done _)
  exact retire_site listed _ _ atPC handler next

/-- A register-writing site fetches, executes and advances by its encoded width. -/
theorem write_step {mapping : LinuxMapping} {before : Machine} {base : Address}
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0) (profile : DecodeProfile before)
    (index : Fin 10) (atPC : before.regs.get? .PC = some (sitePC base index))
    (word : OrdinaryRead mapping before (sitePC base index) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping before (sitePC base index) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping before (sitePC base index + 2#64) 2 (.InstructionFetch ()))
    (register : Register) (value : RegisterType register) (notPC : .nextPC ≠ register)
    (handler : (executeScalar (siteAt index).scalar).run (prepared base index before) =
      .ok (.Retire_Success ()) (put (prepared base index before) register value)) :
    Replay base before [observe base (siteAt index) before] (writeAdvanced base index before register value) := by
  have member : siteAt index ∈ sites := List.getElem_mem index.isLt
  have next : (put (prepared base index before) register value).regs.get? .nextPC =
      some (sequentialTarget base index) := by
    rw [read_put_other _ _ _ _ notPC]
    exact read_put before .nextPC _
  exact fetched_step image even profile member atPC word lower higher handler _ next

/-- The fetched compressed initializer sets the count to one. -/
theorem initialize_fetched {mapping : LinuxMapping} {s : Machine} {base : Address}
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0) (profile : DecodeProfile s)
    (atPC : s.regs.get? .PC = some (sitePC base 1))
    (word : OrdinaryRead mapping s (sitePC base 1) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 1) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 1 + 2#64) 2 (.InstructionFetch ())) :
    Replay base s [observe base (siteAt 1) s] (writeAdvanced base 1 s .x6 1#64) := by
  apply write_step image even profile 1 atPC word lower higher .x6 1#64 (by decide)
  exact execute_initialize (prepared base 1 s)

/-- The fetched threshold instruction sets the comparison constant. -/
theorem threshold_fetched {mapping : LinuxMapping} {s : Machine} {base : Address}
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0) (profile : DecodeProfile s)
    (atPC : s.regs.get? .PC = some (sitePC base 2))
    (word : OrdinaryRead mapping s (sitePC base 2) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 2) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 2 + 2#64) 2 (.InstructionFetch ())) :
    Replay base s [observe base (siteAt 2) s] (writeAdvanced base 2 s .x7 128#64) := by
  apply write_step image even profile 2 atPC word lower higher .x7 128#64 (by decide)
  exact execute_threshold (prepared base 2 s)

/-- The fetched shift discards one seven-bit group. -/
theorem shift_fetched {mapping : LinuxMapping} {s : Machine} {base : Address} (value : Address)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0) (profile : DecodeProfile s)
    (atPC : s.regs.get? .PC = some (sitePC base 4)) (known : s.regs.get? .x5 = some value)
    (word : OrdinaryRead mapping s (sitePC base 4) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 4) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 4 + 2#64) 2 (.InstructionFetch ())) :
    Replay base s [observe base (siteAt 4) s] (writeAdvanced base 4 s .x5 (value >>> 7)) := by
  apply write_step image even profile 4 atPC word lower higher .x5 (value >>> 7) (by decide)
  apply execute_shift
  simpa [prepared, read_put_other] using known

/-- The fetched compressed increment counts the next group. -/
theorem increment_fetched {mapping : LinuxMapping} {s : Machine} {base : Address} (value : Address)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0) (profile : DecodeProfile s)
    (atPC : s.regs.get? .PC = some (sitePC base 5)) (known : s.regs.get? .x6 = some value)
    (word : OrdinaryRead mapping s (sitePC base 5) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 5) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 5 + 2#64) 2 (.InstructionFetch ())) :
    Replay base s [observe base (siteAt 5) s] (writeAdvanced base 5 s .x6 (value + 1#64)) := by
  apply write_step image even profile 5 atPC word lower higher .x6 (value + 1#64) (by decide)
  apply execute_increment
  simpa [prepared, read_put_other] using known

/-- The fetched input load reads an eight-byte value from the granted mapping. -/
theorem load_fetched {mapping : LinuxMapping} {s : Machine} {base : Address} (value : Address)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0) (profile : DecodeProfile s)
    (atPC : s.regs.get? .PC = some (sitePC base 0))
    (word : OrdinaryRead mapping s (sitePC base 0) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 0) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 0 + 2#64) 2 (.InstructionFetch ()))
    (read : (vmem_read (.Regidx 10) 0#64 8 (.Load .Data) false false false).run (prepared base 0 s) =
      .ok (.Ok value) (prepared base 0 s)) :
    Replay base s [observe base (siteAt 0) s] (writeAdvanced base 0 s .x5 value) := by
  apply write_step image even profile 0 atPC word lower higher .x5 value (by decide)
  exact execute_load (prepared base 0 s) value read

/-- The fetched compressed initializer returns a zero status. -/
theorem zero_fetched {mapping : LinuxMapping} {s : Machine} {base : Address}
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0) (profile : DecodeProfile s)
    (atPC : s.regs.get? .PC = some (sitePC base 8))
    (word : OrdinaryRead mapping s (sitePC base 8) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 8) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 8 + 2#64) 2 (.InstructionFetch ())) :
    Replay base s [observe base (siteAt 8) s] (writeAdvanced base 8 s .x10 0#64) := by
  apply write_step image even profile 8 atPC word lower higher .x10 0#64 (by decide)
  exact execute_zero (prepared base 8 s)

/-- The fetched output store retires through the granted eight-byte write. -/
theorem store_fetched {mapping : LinuxMapping} {s written : Machine} {base : Address} (value : Address)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0) (profile : DecodeProfile s)
    (atPC : s.regs.get? .PC = some (sitePC base 7)) (known : s.regs.get? .x6 = some value)
    (word : OrdinaryRead mapping s (sitePC base 7) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 7) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 7 + 2#64) 2 (.InstructionFetch ()))
    (write : (vmem_write (.Regidx 11) 0#64 8 value (.Store .Data) false false false).run (prepared base 7 s) =
      .ok (.Ok true) written)
    (next : written.regs.get? .nextPC = some (sequentialTarget base 7)) :
    Replay base s [observe base (siteAt 7) s] (put written .PC (sequentialTarget base 7)) := by
  have member : siteAt 7 ∈ sites := List.getElem_mem (show (7 : Fin 10).val < sites.length from (7 : Fin 10).isLt)
  apply fetched_step image even profile member atPC word lower higher ?_ _ next
  apply execute_store
  · simpa [prepared, read_put_other] using known
  · exact write

/-- The fetched comparison branches according to the public input value. -/
theorem branch_fetched {mapping : LinuxMapping} {s : Machine} {base : Address} (value : Address)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0) (profile : DecodeProfile s)
    (preparedProfile : DecodeProfile (prepared base 3 s))
    (atPC : s.regs.get? .PC = some (sitePC base 3))
    (known : s.regs.get? .x5 = some value) (threshold : s.regs.get? .x7 = some 128#64)
    (aligned : Sail.BitVec.access (sitePC base 3 + 12#64) 0 = 0#1)
    (word : OrdinaryRead mapping s (sitePC base 3) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 3) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 3 + 2#64) 2 (.InstructionFetch ())) :
    let target := if value.toNat < 128 then sitePC base 3 + 12#64 else sequentialTarget base 3
    let q := prepared base 3 s
    let written := if value.toNat < 128 then put q .nextPC target else q
    Replay base s [observe base (siteAt 3) s] (put written .PC target) := by
  let q := prepared base 3 s
  have pcQ : q.regs.get? .PC = some (sitePC base 3) := by
    simpa [q, prepared, read_put_other] using atPC
  have valueQ : q.regs.get? .x5 = some value := by
    simpa [q, prepared, read_put_other] using known
  have thresholdQ : q.regs.get? .x7 = some 128#64 := by
    simpa [q, prepared, read_put_other] using threshold
  have handler := execute_branch q (sitePC base 3) value pcQ valueQ thresholdQ aligned preparedProfile
  have member : siteAt 3 ∈ sites := List.getElem_mem (show (3 : Fin 10).val < sites.length from (3 : Fin 10).isLt)
  by_cases done : value.toNat < 128
  · simp only [done, if_true]
    have next : (put q .nextPC (sitePC base 3 + 12#64)).regs.get? .nextPC = some (sitePC base 3 + 12#64) := read_put q .nextPC _
    apply fetched_step image even profile member atPC word lower higher ?_ _ next
    simpa [q, done] using handler
  · simp only [done, if_false]
    have next : q.regs.get? .nextPC = some (sequentialTarget base 3) := read_put s .nextPC _
    apply fetched_step image even profile member atPC word lower higher ?_ _ next
    simpa [q, done] using handler

/-- The fetched compressed back edge returns to the comparison. -/
theorem back_fetched {mapping : LinuxMapping} {s : Machine} {base : Address}
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0) (profile : DecodeProfile s)
    (preparedProfile : DecodeProfile (prepared base 6 s))
    (atPC : s.regs.get? .PC = some (sitePC base 6))
    (aligned : Sail.BitVec.access (sitePC base 6 - 10#64) 0 = 0#1)
    (word : OrdinaryRead mapping s (sitePC base 6) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 6) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 6 + 2#64) 2 (.InstructionFetch ())) :
    let target := sitePC base 6 - 10#64
    let written := put (prepared base 6 s) .nextPC target
    Replay base s [observe base (siteAt 6) s] (put written .PC target) := by
  let q := prepared base 6 s
  have pcQ : q.regs.get? .PC = some (sitePC base 6) := by
    simpa [q, prepared, read_put_other] using atPC
  have nextQ : q.regs.get? .nextPC = some (sequentialTarget base 6) := read_put s .nextPC _
  have handler := execute_back q (sitePC base 6) (sequentialTarget base 6) pcQ nextQ aligned preparedProfile
  have member : siteAt 6 ∈ sites := List.getElem_mem (show (6 : Fin 10).val < sites.length from (6 : Fin 10).isLt)
  have next := read_put q .nextPC (sitePC base 6 - 10#64)
  apply fetched_step image even profile member atPC word lower higher ?_ _ next
  exact handler

/-- The fetched compressed return transfers to the aligned link register. -/
theorem return_fetched {mapping : LinuxMapping} {s : Machine} {base : Address} (target : Address)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0) (profile : DecodeProfile s)
    (preparedProfile : DecodeProfile (prepared base 9 s))
    (atPC : s.regs.get? .PC = some (sitePC base 9)) (link : s.regs.get? .x1 = some target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (word : OrdinaryRead mapping s (sitePC base 9) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 9) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 9 + 2#64) 2 (.InstructionFetch ())) :
    let written := put (prepared base 9 s) .nextPC target
    Replay base s [observe base (siteAt 9) s] (put written .PC target) := by
  let q := prepared base 9 s
  have linkQ : q.regs.get? .x1 = some target := by
    simpa [q, prepared, read_put_other] using link
  have nextQ : q.regs.get? .nextPC = some (sequentialTarget base 9) := read_put s .nextPC _
  have handler := execute_return q target (sequentialTarget base 9) linkQ nextQ aligned preparedProfile
  have member : siteAt 9 ∈ sites := List.getElem_mem (show (9 : Fin 10).val < sites.length from (9 : Fin 10).isLt)
  have next := read_put q .nextPC target
  apply fetched_step image even profile member atPC word lower higher ?_ _ next
  exact handler

theorem Replay.trans {base : Address} {a b c : Machine} {x y : List Observation}
    (first : Replay base a x b) (next : Replay base b y c) : Replay base a (x ++ y) c := by
  induction first with
  | done => exact next
  | next site member atPC fetched decoded retired _ ih =>
    exact .next site member atPC fetched decoded retired (ih next)

end Libp2p.VarintLength.RISCV64
