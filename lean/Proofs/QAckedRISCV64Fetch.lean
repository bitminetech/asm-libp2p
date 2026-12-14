import Proofs.QAckedRISCV64Decode
import Proofs.MplexHeaderRISCV64
import Proofs.HandleRISCV64Steps
import Proofs.VarintLengthRISCV64Fetch

noncomputable section

namespace Libp2p.QAcked.RISCV64

variable [placement : Placement]

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Handle.RISCV64 (Machine Site)
open YamuxHeader.RISCV64 (Encoding)
open MplexHeader.RISCV64 (jumpWord)
open Libp2p.VarintLength.RISCV64 (DecodeProfile address_offset region_contains_offset)

private def lowBits : Encoding → BitVec 16
  | .compressed bits => bits
  | .base bits => bits.setWidth 16

omit placement in
theorem code_span (base : Address) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (offset width : Nat) (bound : offset + width ≤ executableExtent) :
    Span ⟨base, executableExtent⟩ (base + BitVec.ofNat 64 offset) width := by
  intro i inside
  rw [address_offset]
  exact region_contains_offset _ valid _ (show offset + i < executableExtent by omega)

theorem image_length : image.length = 110 := rfl

theorem site_bounds {site : Site} (listed : site ∈ sites) :
    site.offset + 4 ≤ executableExtent ∧ site.offset % 2 = 0 ∧
      site.offset + 2 ≤ image.length := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [image_length] <;> decide +kernel

omit placement in
private theorem word_low (word : BitVec 32) :
    BitVec.append (word.extractLsb' 8 8) (word.extractLsb' 0 8) = word.setWidth 16 :=
  BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (x := word) (by decide : 8 = 0 + 8)

omit placement in
private theorem word_join (word : BitVec 32) :
    BitVec.append (BitVec.append (word.extractLsb' 24 8) (word.extractLsb' 16 8))
      (word.setWidth 16) = word := by
  have high := BitVec.extractLsb'_append_extractLsb'_eq_extractLsb'
    (x := word) (len₂ := 8) (by decide : 24 = 16 + 8)
  have full := BitVec.extractLsb'_append_extractLsb'_eq_extractLsb'
    (x := word) (len₂ := 16) (by decide : 16 = 0 + 16)
  exact (congrArg (fun x => x ++ word.setWidth 16) high).trans
    (full.trans BitVec.extractLsb'_eq_self)

private theorem linked_site {site : Site} (listed : site ∈ sites) :
    (image.drop site.offset).take site.encoding.width = site.encoding.bytes := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem linked_byte {site : Site} (listed : site ∈ sites) (i : Nat)
    (inside : i < site.encoding.width) :
    image[site.offset + i]! = site.encoding.bytes[i]! := by
  simp only [List.getElem!_eq_getElem?_getD]
  have linked := congrArg (fun (bytes : List (BitVec 8)) => bytes[i]?) (linked_site listed)
  change ((image.drop site.offset).take site.encoding.width)[i]? = site.encoding.bytes[i]? at linked
  rw [List.getElem?_take_of_lt inside, List.getElem?_drop] at linked
  rw [linked]

private theorem lower_linked {site : Site} (listed : site ∈ sites) :
    BitVec.append image[site.offset + 1]! image[site.offset]! = lowBits site.encoding := by
  have width : 1 < site.encoding.width := by cases site.encoding <;> simp [Encoding.width]
  rw [linked_byte listed 1 width]
  conv => lhs; arg 2; rw [← Nat.add_zero site.offset, linked_byte listed 0 (by omega)]
  cases enc : site.encoding with
  | compressed bits => exact BitVec.extractLsb'_append_extractLsb' (x := bits)
  | base bits => exact word_low bits

private theorem upper_linked {site : Site} (listed : site ∈ sites) {word : BitVec 32}
    (baseForm : site.encoding = .base word) :
    site.offset + 4 ≤ image.length ∧
      BitVec.append (BitVec.append image[site.offset + 3]! image[site.offset + 2]!)
        (lowBits site.encoding) = word := by
  have width : site.encoding.width = 4 := by simp [baseForm, Encoding.width]
  refine ⟨?_, ?_⟩
  · have length : (image.drop site.offset |>.take site.encoding.width).length =
        site.encoding.bytes.length := congrArg List.length (linked_site listed)
    simp only [List.length_take, List.length_drop, width] at length
    have bytes : (Encoding.base word).bytes.length = 4 := rfl
    rw [baseForm, bytes] at length
    omega
  · rw [linked_byte listed 3 (by omega), linked_byte listed 2 (by omega), baseForm]
    exact word_join word

omit placement in
private theorem aligned_offset (base : Address) (baseEven : base.toNat % 2 = 0)
    (offset : Nat) (offsetEven : offset % 2 = 0) :
    Sail.BitVec.access (base + BitVec.ofNat 64 offset) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), baseEven, offsetEven]

omit placement in
private theorem jal_width (imm : BitVec 20) : isRVC ((jumpWord imm).setWidth 16) = false := by
  have extract : ((jumpWord imm).setWidth 16).extractLsb' 0 2 = 3#2 := by
    change ((jumpWord imm).extractLsb' 0 16).extractLsb' 0 2 = 3#2
    rw [BitVec.extractLsb'_extractLsb'_of_le (by decide : 0 + 2 ≤ 16)]
    unfold jumpWord
    exact BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 2 ≤ 12)
  simp only [isRVC, Sail.BitVec.extractLsb, BitVec.extractLsb, extract,
    beq_self_eq_true, Functions.not, Bool.not_true]

set_option maxHeartbeats 2500000 in
private theorem fetched_width {site : Site} (listed : site ∈ sites) (upper : BitVec 16)
    (word : ∀ bits, site.encoding = .base bits → BitVec.append upper (lowBits site.encoding) = bits) :
    (if isRVC (lowBits site.encoding) then .F_RVC (lowBits site.encoding)
      else .F_Base (BitVec.append upper (lowBits site.encoding))) = (Handle.RISCV64.Encoding.fetchResult site.encoding) := by
  cases shape : site.encoding with
  | compressed bits =>
    have kind : isRVC bits = true := by
      simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases shape <;> decide +kernel
    simp [Handle.RISCV64.Encoding.fetchResult, lowBits, kind]
  | base bits =>
    have kind : isRVC (bits.setWidth 16) = false := by
      simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases shape <;> first | exact jal_width _ | decide +kernel
    have full := word bits shape
    rw [shape] at full
    simp [Handle.RISCV64.Encoding.fetchResult, lowBits, kind, lowBits] at full ⊢
    exact full

omit placement in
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
    (fetch ()).run s = .ok ((Handle.RISCV64.Encoding.fetchResult site.encoding)) s := by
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

theorem fetched_step {mapping : LinuxMapping} {before written : Machine} {base : Address}
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0) (profile : DecodeProfile before)
    (i : Fin 48) (atPC : before.regs.get? .PC = some (sitePC base i))
    (word : OrdinaryRead mapping before (sitePC base i) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping before (sitePC base i) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping before (sitePC base i + 2#64) 2 (.InstructionFetch ()))
    (handler : (executeScalar (siteAt i).scalar).run
      (put before .nextPC (sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width)) =
        .ok (.Retire_Success ()) written)
    (target : Address) (next : written.regs.get? .nextPC = some target) :
    fetchedStep base i before (put written .PC target) := by
  have listed : siteAt i ∈ sites := List.getElem_mem i.isLt
  exact ⟨atPC, fetch_site image even profile listed atPC word lower higher,
    decoded_with_extensions before profile.compressed profile.noLandingPads listed, retire_site listed _ _ atPC handler next⟩

structure FetchContext (mapping : LinuxMapping) (s : Machine) (base : Address) (i : Fin 48) : Prop where
  image : ImageMapped mapping base
  aligned : base.toNat % 2 = 0
  profile : DecodeProfile s
  pc : s.regs.get? .PC = some (sitePC base i)
  word : OrdinaryRead mapping s (sitePC base i) 4 (.InstructionFetch ())
  lower : OrdinaryRead mapping s (sitePC base i) 2 (.InstructionFetch ())
  higher : OrdinaryRead mapping s (sitePC base i + 2#64) 2 (.InstructionFetch ())

theorem FetchContext.retire {mapping : LinuxMapping} {s t : Machine} {base : Address} {i : Fin 48}
    (ready : FetchContext mapping s base i)
    (effect : (executeScalar (siteAt i).scalar).run (prepare base i s) =
      .ok (.Retire_Success ()) t)
    (target : Address) (next : t.regs.get? .nextPC = some target) :
    fetchedStep base i s (put t .PC target) :=
  fetched_step ready.image ready.aligned ready.profile i ready.pc ready.word ready.lower ready.higher effect target next

theorem FetchContext.write_register {mapping : LinuxMapping} {s : Machine} {base : Address} {i : Fin 48}
    (ready : FetchContext mapping s base i) (r : Register) (v : RegisterType r) (apart : .nextPC ≠ r)
    (effect : (executeScalar (siteAt i).scalar).run (prepare base i s) =
      .ok (.Retire_Success ()) (put (prepare base i s) r v)) :
    fetchedStep base i s (put (put (prepare base i s) r v) .PC (sequential base i)) := by
  apply ready.retire effect
  rw [read_put_other _ _ _ _ apart]
  exact read_put _ _ _

end Libp2p.QAcked.RISCV64
