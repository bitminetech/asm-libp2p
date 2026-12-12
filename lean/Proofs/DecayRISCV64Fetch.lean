import Proofs.VarintLengthRISCV64Fetch
import Proofs.DecayRISCV64Decode

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (address_offset region_contains_offset aligned_offset)


private def lowBits : YamuxHeader.RISCV64.Encoding → BitVec 16
  | .compressed bits => bits
  | .base bits => bits.setWidth 16

theorem code_span (base : Address) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (offset width : Nat) (bound : offset + width ≤ executableExtent) :
    Span ⟨base, executableExtent⟩ (base + BitVec.ofNat 64 offset) width := by
  intro i inside
  rw [address_offset]
  exact region_contains_offset _ valid _ (show offset + i < executableExtent by omega)

private def siteCheck (site : Site) : Bool :=
  let offset := site.offset
  let half := BitVec.append imageBits[offset + 1]! imageBits[offset]!
  decide (offset + 4 ≤ executableExtent ∧ offset % 2 = 0 ∧ offset + 2 ≤ imageBits.length) &&
    (half == lowBits site.encoding) &&
      match site.encoding with
      | .compressed word => isRVC word
      | .base word => !isRVC (word.setWidth 16) && decide (offset + 4 ≤ imageBits.length) &&
          (BitVec.append (BitVec.append imageBits[offset + 3]! imageBits[offset + 2]!) half == word)

set_option maxRecDepth 1000000 in
private theorem sites_checked : sites.all siteCheck = true := by decide +kernel

private theorem site_checked {site : Site} (listed : site ∈ sites) : siteCheck site = true :=
  List.all_eq_true.mp sites_checked site listed

theorem site_bounds {site : Site} (listed : site ∈ sites) :
    site.offset + 4 ≤ executableExtent ∧ site.offset % 2 = 0 ∧ site.offset + 2 ≤ imageBits.length :=
  of_decide_eq_true ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (site_checked listed)).1).1)

private theorem lower_linked {site : Site} (listed : site ∈ sites) :
    BitVec.append imageBits[site.offset + 1]! imageBits[site.offset]! = lowBits site.encoding :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (site_checked listed)).1).2

private theorem upper_linked {site : Site} (listed : site ∈ sites) {word : BitVec 32}
    (baseForm : site.encoding = .base word) :
    site.offset + 4 ≤ imageBits.length ∧
      BitVec.append (BitVec.append imageBits[site.offset + 3]! imageBits[site.offset + 2]!)
        (lowBits site.encoding) = word := by
  have form := (Bool.and_eq_true_iff.mp (site_checked listed)).2
  rw [baseForm] at form
  refine ⟨of_decide_eq_true ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp form).1).2), ?_⟩
  rw [← lower_linked listed]
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp form).2

private theorem fetched_width {site : Site} (listed : site ∈ sites) (upper : BitVec 16)
    (word : ∀ bits, site.encoding = .base bits → BitVec.append upper (lowBits site.encoding) = bits) :
    (if isRVC (lowBits site.encoding) then .F_RVC (lowBits site.encoding)
      else .F_Base (BitVec.append upper (lowBits site.encoding))) = fetchedEncoding site.encoding := by
  have form := (Bool.and_eq_true_iff.mp (site_checked listed)).2
  cases shape : site.encoding with
  | compressed bits =>
    rw [shape] at form
    simp only [fetchedEncoding, lowBits, form, if_true]
  | base bits =>
    rw [shape] at form
    have negated := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp form).1).1
    have kind : isRVC (bits.setWidth 16) = false := by
      cases k : isRVC (bits.setWidth 16) <;> simp_all
    have full := word bits shape
    rw [shape] at full
    simp only [fetchedEncoding, lowBits, kind, Bool.false_eq_true, if_false] at full ⊢
    rw [full]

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
    {site : Site} (listed : site ∈ sites) (atPC : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (word : OrdinaryRead mapping s (base + BitVec.ofNat 64 site.offset) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (base + BitVec.ofNat 64 site.offset) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (base + BitVec.ofNat 64 site.offset + 2#64) 2 (.InstructionFetch ())) :
    (fetch ()).run s = .ok (fetchedEncoding site.encoding) s := by
  let address := base + BitVec.ofNat 64 site.offset
  let upper := mappedBytes mapping (address + 2#64) 2
  obtain ⟨_, offsetEven, lowBound⟩ := site_bounds listed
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

end Libp2p.Decay.RISCV64
