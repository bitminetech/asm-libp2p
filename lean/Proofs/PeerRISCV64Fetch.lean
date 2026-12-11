import Proofs.PeerRISCV64Decode
import Proofs.MplexHeaderRISCV64
import Proofs.HandleRISCV64Steps
import Proofs.VarintLengthRISCV64Fetch

noncomputable section

namespace Libp2p.Peer.RISCV64

variable [placement : Placement]

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine Site)
open YamuxHeader.RISCV64 (Encoding)
open MplexHeader.RISCV64 (jumpWord jumpOffset execute_stack_adjust execute_call execute_stack_store execute_saved_return stack_write_from_RAM)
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

theorem image_length : image.length = 70 := rfl

theorem site_bounds {site : Site} (listed : site ∈ sites) :
    site.offset + 4 ≤ executableExtent ∧ site.offset % 2 = 0 ∧
      site.offset + 2 ≤ image.length := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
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
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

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
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases shape <;> decide +kernel
    simp [Handle.RISCV64.Encoding.fetchResult, lowBits, kind]
  | base bits =>
    have kind : isRVC (bits.setWidth 16) = false := by
      simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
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
    (i : Fin 28) (atPC : before.regs.get? .PC = some (sitePC base i))
    (word : OrdinaryRead mapping before (sitePC base i) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping before (sitePC base i) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping before (sitePC base i + 2#64) 2 (.InstructionFetch ()))
    (handler : (Handle.RISCV64.executeScalar (siteAt i).scalar).run
      (put before .nextPC (sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width)) =
        .ok (.Retire_Success ()) written)
    (target : Address) (next : written.regs.get? .nextPC = some target) :
    fetchedStep base i before (put written .PC target) := by
  have listed : siteAt i ∈ sites := List.getElem_mem i.isLt
  exact ⟨atPC, fetch_site image even profile listed atPC word lower higher,
    decoded_with_extensions before profile.compressed profile.noLandingPads listed, retire_site listed _ _ atPC handler next⟩

structure FetchContext (mapping : LinuxMapping) (s : Machine) (base : Address) (i : Fin 28) : Prop where
  image : ImageMapped mapping base
  aligned : base.toNat % 2 = 0
  profile : DecodeProfile s
  pc : s.regs.get? .PC = some (sitePC base i)
  word : OrdinaryRead mapping s (sitePC base i) 4 (.InstructionFetch ())
  lower : OrdinaryRead mapping s (sitePC base i) 2 (.InstructionFetch ())
  higher : OrdinaryRead mapping s (sitePC base i + 2#64) 2 (.InstructionFetch ())

theorem FetchContext.retire {mapping : LinuxMapping} {s t : Machine} {base : Address} {i : Fin 28}
    (ready : FetchContext mapping s base i)
    (effect : (Handle.RISCV64.executeScalar (siteAt i).scalar).run (prepare base i s) =
      .ok (.Retire_Success ()) t)
    (target : Address) (next : t.regs.get? .nextPC = some target) :
    fetchedStep base i s (put t .PC target) :=
  fetched_step ready.image ready.aligned ready.profile i ready.pc ready.word ready.lower ready.higher effect target next

theorem FetchContext.write_register {mapping : LinuxMapping} {s : Machine} {base : Address} {i : Fin 28}
    (ready : FetchContext mapping s base i) (r : Register) (v : RegisterType r) (apart : .nextPC ≠ r)
    (effect : (Handle.RISCV64.executeScalar (siteAt i).scalar).run (prepare base i s) =
      .ok (.Retire_Success ()) (put (prepare base i s) r v)) :
    fetchedStep base i s (put (put (prepare base i s) r v) .PC (sequential base i)) := by
  refine ready.retire effect (sequential base i) ?_
  rw [read_put_other _ _ _ _ apart]
  exact read_put _ _ _

theorem stack_enter {mapping : LinuxMapping} {s : Machine} {base sp : Address}
    (ready : FetchContext mapping s base 0) (spReg : s.regs.get? .x2 = some sp) :
    fetchedStep base 0 s (put (put (prepare base 0 s) .x2 (sp + (-64#64))) .PC (sequential base 0)) := by
  apply ready.write_register .x2 _ (by decide)
  have r : (prepare base 0 s).regs.get? .x2 = some sp := by
    rw [prepare, read_put_other _ _ _ _ (by decide)]
    exact spReg
  exact execute_stack_adjust (prepare base 0 s) sp (-64#12) r

theorem stack_leave {mapping : LinuxMapping} {s : Machine} {base sp : Address}
    (ready : FetchContext mapping s base 26) (spReg : s.regs.get? .x2 = some sp) :
    fetchedStep base 26 s (put (put (prepare base 26 s) .x2 (sp + 64#64)) .PC (sequential base 26)) := by
  apply ready.write_register .x2 _ (by decide)
  have r : (prepare base 26 s).regs.get? .x2 = some sp := by
    rw [prepare, read_put_other _ _ _ _ (by decide)]
    exact spReg
  exact execute_stack_adjust (prepare base 26 s) sp 64 r

theorem call_leaf {mapping : LinuxMapping} {s : Machine} {base : Address}
    (ready : FetchContext mapping s base 13)
    (compressed : (currentlyEnabled .Ext_Zca).run (prepare base 13 s) = .ok true (prepare base 13 s))
    (aligned : Sail.BitVec.access (leaf base) 0 = 0#1) :
    fetchedStep base 13 s (put (put (put (prepare base 13 s) .nextPC (leaf base)) .x1
      (sequential base 13)) .PC (leaf base)) := by
  have current : (prepare base 13 s).regs.get? .PC = some (sitePC base 13) := by
    rw [prepare, read_put_other _ _ _ _ (by decide)]
    exact ready.pc
  have destination : sitePC base 13 + (jumpOffset immediate).signExtend 64 = leaf base :=
    call_target base
  have grant : Sail.BitVec.access (sitePC base 13 + (jumpOffset immediate).signExtend 64) 0 = 0#1 :=
    destination.symm ▸ aligned
  have effect := execute_call (prepare base 13 s) (sitePC base 13) (sequential base 13)
    (jumpOffset immediate) current (read_put _ _ _) grant compressed
  rw [destination] at effect
  refine ready.retire effect (leaf base) ?_
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem FetchContext.store_stack {mapping : LinuxMapping} {s t : Machine}
    {base : Address} {i : Fin 28} (ready : FetchContext mapping s base i)
    (src : regidx) (imm : BitVec 12) (word : BitVec 64)
    (instruction : (siteAt i).scalar = .STORE (imm, src, .Regidx 2, 8))
    (known : (rX_bits src).run (prepare base i s) = .ok word (prepare base i s))
    (write : (vmem_write (.Regidx 2) (imm.signExtend 64) 8 word
      (.Store .Data) false false false).run (prepare base i s) = .ok (.Ok true) t)
    (next : t.regs.get? .nextPC = some (sequential base i)) :
    fetchedStep base i s (put t .PC (sequential base i)) := by
  apply ready.retire _ (sequential base i) next
  rw [instruction]
  exact execute_stack_store _ _ src imm word known write

theorem FetchContext.load_word {mapping : LinuxMapping} {s t : Machine}
    {base : Address} {i : Fin 28} (ready : FetchContext mapping s base i)
    (src dst : regidx) (imm : BitVec 12) (word : BitVec 64)
    (instruction : (siteAt i).scalar = .LOAD (imm, src, dst, false, 8))
    (read : (vmem_read src (imm.signExtend 64) 8
      (.Load .Data) false false false).run (prepare base i s) = .ok (.Ok word) (prepare base i s))
    (write : (wX_bits dst word).run (prepare base i s) = .ok () t)
    (next : t.regs.get? .nextPC = some (sequential base i)) :
    fetchedStep base i s (put t .PC (sequential base i)) := by
  apply ready.retire _ (sequential base i) next
  rw [instruction]
  exact Handle.RISCV64.execute_load _ imm src dst word _ write read

theorem return_to_caller {mapping : LinuxMapping} {s : Machine} {base target : Address}
    (ready : FetchContext mapping s base 27) (link : s.regs.get? .x1 = some target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run (prepare base 27 s) = .ok true (prepare base 27 s))
    (landing : (currentlyEnabled .Ext_Zicfilp).run (prepare base 27 s) = .ok false (prepare base 27 s)) :
    fetchedStep base 27 s (put (put (prepare base 27 s) .nextPC target) .PC target) := by
  have atLink : (prepare base 27 s).regs.get? .x1 = some target := by
    rw [prepare, read_put_other _ _ _ _ (by decide)]
    exact link
  exact ready.retire (execute_saved_return _ target (sequential base 27) atLink
    (read_put _ _ _) aligned compressed landing) target (read_put _ _ _)

theorem FetchContext.store_to_RAM {mapping : LinuxMapping} {s : Machine}
    {base sp address physical : Address} {i : Fin 28}
    (ready : FetchContext mapping s base i) (src : regidx) (imm : BitVec 12) (word : BitVec 64)
    (instruction : (siteAt i).scalar = .STORE (imm, src, .Regidx 2, 8))
    (known : (rX_bits src).run (prepare base i s) = .ok word (prepare base i s))
    (ram : Libp2p.VarintLength.RISCV64.OrdinaryWordWrite (prepare base i s) address physical)
    (aligned : address.toNat % 8 = 0) (stack : s.regs.get? .x2 = some sp)
    (effective : sp + imm.signExtend 64 = address) :
    fetchedStep base i s (put (Libp2p.VarintLength.RISCV64.patchWord
      (prepare base i s) physical word) .PC (sequential base i)) := by
  have pointer : (prepare base i s).regs.get? .x2 = some sp := by
    rw [prepare, read_put_other _ _ _ _ (by decide)]
    exact stack
  have write := stack_write_from_RAM (word := word) ram aligned pointer effective
  refine ready.store_stack src imm word instruction known write ?_
  change (prepare base i s).regs.get? .nextPC = some (sequential base i)
  exact read_put _ _ _

end Libp2p.Peer.RISCV64
