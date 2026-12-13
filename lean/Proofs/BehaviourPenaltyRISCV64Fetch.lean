import Proofs.VarintLengthRISCV64Fetch
import Proofs.BehaviourPenaltyRISCV64Decode

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (address_offset region_contains_offset aligned_offset)


private def lowBits : Encoding → BitVec 16
  | .compressed bits => bits
  | .base bits => bits.setWidth 16

theorem code_span (base : Address) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (offset width : Nat) (bound : offset + width ≤ executableExtent) :
    Span ⟨base, executableExtent⟩ (base + BitVec.ofNat 64 offset) width := by
  intro i inside
  rw [address_offset]
  exact region_contains_offset _ valid _ (show offset + i < executableExtent by omega)

private def encodingFacts (site : Nat × Encoding) : Prop :=
  site.1 + 4 ≤ executableExtent ∧ site.1 % 2 = 0 ∧ site.1 + 2 ≤ image.length ∧
  BitVec.append image[site.1 + 1]! image[site.1]! = lowBits site.2 ∧
  match site.2 with
  | .compressed bits => isRVC bits = true
  | .base bits => isRVC (bits.setWidth 16) = false ∧ site.1 + 4 ≤ image.length ∧
      BitVec.append (BitVec.append image[site.1 + 3]! image[site.1 + 2]!)
        (lowBits site.2) = bits

private instance (site : Nat × Encoding) : Decidable (encodingFacts site) := by
  unfold encodingFacts
  obtain ⟨offset, enc⟩ := site
  cases enc <;> infer_instance

private theorem facts {site : Nat × Encoding} (listed : site ∈ layout) : encodingFacts site := by
  have all : (layout.all (fun site => decide (encodingFacts site))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all site listed)

theorem site_bounds {site : Nat × Encoding} (listed : site ∈ layout) :
    site.1 + 4 ≤ executableExtent ∧ site.1 % 2 = 0 ∧ site.1 + 2 ≤ image.length := by
  obtain ⟨wide, even, lower, _, _⟩ := facts listed
  exact ⟨wide, even, lower⟩

private theorem lower_linked {site : Nat × Encoding} (listed : site ∈ layout) :
    BitVec.append image[site.1 + 1]! image[site.1]! = lowBits site.2 :=
  (facts listed).2.2.2.1

private theorem upper_linked {site : Nat × Encoding} (listed : site ∈ layout) {word : BitVec 32}
    (baseForm : site.2 = .base word) :
    site.1 + 4 ≤ image.length ∧
      BitVec.append (BitVec.append image[site.1 + 3]! image[site.1 + 2]!)
        (lowBits site.2) = word := by
  have all := (facts listed).2.2.2.2
  rw [baseForm] at all
  simpa [baseForm] using all.2

private theorem fetched_width {site : Nat × Encoding} (listed : site ∈ layout) (upper : BitVec 16)
    (word : ∀ bits, site.2 = .base bits → BitVec.append upper (lowBits site.2) = bits) :
    (if isRVC (lowBits site.2) then .F_RVC (lowBits site.2)
      else .F_Base (BitVec.append upper (lowBits site.2))) = Encoding.fetchResult site.2 := by
  have info := (facts listed).2.2.2.2
  cases shape : site.2 with
  | compressed bits =>
    rw [shape] at info
    have kind : isRVC bits = true := info
    simp [Encoding.fetchResult, lowBits, kind]
  | base bits =>
    rw [shape] at info
    have kind : isRVC (bits.setWidth 16) = false := info.1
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
    (baseEven : base.toNat % 2 = 0) (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    {site : Nat × Encoding} (listed : site ∈ layout) (atPC : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.1))
    (word : OrdinaryRead mapping s (base + BitVec.ofNat 64 site.1) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (base + BitVec.ofNat 64 site.1) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (base + BitVec.ofNat 64 site.1 + 2#64) 2 (.InstructionFetch ())) :
    (fetch ()).run s = .ok (Encoding.fetchResult site.2) s := by
  let address := base + BitVec.ofNat 64 site.1
  let upper := mappedBytes mapping (address + 2#64) 2
  obtain ⟨_, offsetEven, lowBound⟩ := site_bounds listed
  have aligned := aligned_offset base baseEven site.1 offsetEven
  have low : mappedBytes mapping address 2 = lowBits site.2 := by
    rw [mappedBytes_two]
    change BitVec.append (mapping.byteAt (base + BitVec.ofNat 64 site.1 + BitVec.ofNat 64 1))
      (mapping.byteAt (base + BitVec.ofNat 64 site.1)) = lowBits site.2
    rw [address_offset, image _ (by omega), image _ (by omega)]
    exact lower_linked listed
  have full (bits : BitVec 32) (shape : site.2 = .base bits) :
      BitVec.append upper (lowBits site.2) = bits := by
    obtain ⟨bound, value⟩ := upper_linked listed shape
    unfold upper
    rw [mappedBytes_two]
    change BitVec.append
      (BitVec.append
        (mapping.byteAt (base + BitVec.ofNat 64 site.1 + BitVec.ofNat 64 2 + BitVec.ofNat 64 1))
        (mapping.byteAt (base + BitVec.ofNat 64 site.1 + BitVec.ofNat 64 2)))
      (lowBits site.2) = bits
    simp only [address_offset]
    rw [image (site.1 + 3) (by omega), image (site.1 + 2) (by omega)]
    exact value
  have fetched := fetch_packet s address (lowBits site.2) atPC aligned compressed
    word lower higher low
  have decoded := fetched_width listed upper full
  change (fetch ()).run s =
    .ok (if isRVC (lowBits site.2) then .F_RVC (lowBits site.2)
      else .F_Base (BitVec.append upper (lowBits site.2))) s at fetched
  rw [decoded] at fetched
  exact fetched

end Libp2p.BehaviourPenalty.RISCV64
