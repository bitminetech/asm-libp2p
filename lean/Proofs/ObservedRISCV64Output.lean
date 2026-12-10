import Proofs.ObservedRISCV64Program
import Proofs.VarintPutRISCV64Output

namespace Libp2p.Observed.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintPut.RISCV64 (Machine patchByte patchWord patchBytes address_offset
  patchOutput_view_index patchWord_view_index patchWord_view_outside patchBytes_view_outside)

def octets (p : Placement) (s : Machine) (a : Address) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => (p.view s).byteAt a :: octets p s (a + 1#64) n

theorem octets_length (p : Placement) (s : Machine) (a : Address) (n : Nat) :
    (octets p s a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [octets, ih]

def payload (p : Placement) (s : Machine) (address selector : Address) : List (BitVec 8) :=
  let family := mappedBytes (p.view s) address 8
  let select := mappedBytes (p.view s) selector 8
  let port := mappedBytes (p.view s) (address + 8#64) 8
  [ipTag family] ++ octets p s (address + 16#64) (ipSize family) ++
    (if select = 0 then [6#8] else [145#8, 2#8]) ++ [(port >>> 8).truncate 8, port.truncate 8] ++
    (if select = 0 then [] else [205#8, 3#8])

theorem payload_length (p : Placement) (s : Machine) (address selector : Address) :
    (payload p s address selector).length =
      endOffset (mappedBytes (p.view s) address 8) (mappedBytes (p.view s) selector 8) - 8 := by
  simp only [payload, List.length_append, List.length_cons, List.length_nil, octets_length,
    endOffset, suffixOffset, portOffset, transportOffset, transportSize, suffixSize]
  by_cases h : mappedBytes (p.view s) selector 8 = (0 : Address)
  · simp only [if_pos h, List.length_cons, List.length_nil]
    omega
  · simp only [if_neg h, List.length_cons, List.length_nil]
    omega

private theorem patchBytes_append (p : Placement) (s : Machine) (address : Address)
    (a b : List (BitVec 8)) :
    patchBytes p s address (a ++ b) =
      patchBytes p (patchBytes p s address a) (address + BitVec.ofNat 64 a.length) b := by
  induction a generalizing s address with
  | nil => simp [patchBytes]
  | cons byte tail ih =>
    simp only [List.cons_append, patchBytes, List.length_cons]
    rw [ih, show 1#64 = BitVec.ofNat 64 1 from rfl, address_offset, Nat.add_comm 1]

private theorem copyMemory_eq (p : Placement) (s t : Machine) (source dest : Address) (n : Nat) :
    copyMemory p s source dest n t = patchBytes p t dest (octets p s source n) := by
  induction n generalizing t source dest with
  | zero => rfl
  | succ n ih => exact ih _ _ _

def ipPayload (p : Placement) (s : Machine) (address : Address) : List (BitVec 8) :=
  ipTag (mappedBytes (p.view s) address 8) ::
    octets p s (address + 16#64) (ipSize (mappedBytes (p.view s) address 8))

def transportPayload (select : Address) : List (BitVec 8) :=
  if select = 0 then [6#8] else [145#8, 2#8]

def portPayload (port : Address) : List (BitVec 8) := [(port >>> 8).truncate 8, port.truncate 8]

def suffixPayload (select : Address) : List (BitVec 8) := if select = 0 then [] else [205#8, 3#8]

private theorem ipMemory_eq (p : Placement) (s : Machine) (address out : Address) :
    ipMemory p s address out = (patchBytes p (clearMem p s out) (out + 8#64) (ipPayload p s address)).mem := by
  unfold ipMemory copyData ipPayload
  dsimp only
  rw [copyMemory_eq]
  simp only [patchBytes, BitVec.add_assoc, BitVec.reduceAdd]

private theorem transport_eq (p : Placement) (select cursor : Address) (s : Machine) :
    addTransport p select cursor s = patchBytes p s cursor (transportPayload select) := by
  unfold addTransport transportPayload
  split <;> rfl

private theorem port_eq (p : Placement) (port cursor : Address) (s : Machine) :
    addPort p port cursor s = patchBytes p s cursor (portPayload port) := rfl

private theorem suffix_eq (p : Placement) (select cursor : Address) (s : Machine) :
    addSuffix p select cursor s = patchBytes p s cursor (suffixPayload select) := by
  unfold addSuffix suffixPayload
  split <;> rfl

private theorem transportPayload_length (select : Address) : (transportPayload select).length = transportSize select := by
  unfold transportPayload transportSize
  split <;> rfl

theorem observation_payload (p : Placement) (s : Machine) (address selector out : Address) :
    observationMemory p s address selector out =
      (patchWord (patchBytes p (clearMem p s out) (out + 8#64) (payload p s address selector))
        (p.physical out) (BitVec.ofNat 64 (payload p s address selector).length)).mem := by
  rw [payload_length]
  unfold observationMemory
  apply Libp2p.VarintPut.RISCV64.patchWord_mem_congr
  let initial := patchBytes p (clearMem p s out) (out + 8#64) (ipPayload p s address)
  have start : ({s with mem := ipMemory p s address out} : Machine).mem = initial.mem :=
    ipMemory_eq p s address out
  let family := mappedBytes (p.view s) address 8
  let select := mappedBytes (p.view s) selector 8
  let port := mappedBytes (p.view s) (address + 8#64) 8
  change (networkMemory p s address selector out {s with mem := ipMemory p s address out}).mem =
    (patchBytes p (clearMem p s out) (out + 8#64)
      (((ipPayload p s address ++ transportPayload select) ++ portPayload port) ++ suffixPayload select)).mem
  rw [patchBytes_append, patchBytes_append, patchBytes_append]
  unfold networkMemory
  dsimp only
  rw [transport_eq, port_eq, suffix_eq]
  simp only [List.length_append, ipPayload, List.length_cons, octets_length, transportPayload_length,
    portPayload, List.length_nil, ← address_offset, transportOffset, portOffset, suffixOffset]
  have firstOffset : out + 8#64 + BitVec.ofNat 64 (ipSize (mappedBytes (p.view s) address 8)) + 1#64 =
      out + 9#64 + BitVec.ofNat 64 (ipSize (mappedBytes (p.view s) address 8)) := by
    rw [BitVec.add_assoc (out + 8#64), BitVec.add_comm (BitVec.ofNat 64 (ipSize family)) 1#64,
      ← BitVec.add_assoc, BitVec.add_assoc out 8#64]
    rfl
  rw [firstOffset]
  simp only [BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
  apply Libp2p.VarintPut.RISCV64.patchBytes_mem_congr
  apply Libp2p.VarintPut.RISCV64.patchBytes_mem_congr
  apply Libp2p.VarintPut.RISCV64.patchBytes_mem_congr
  exact start

private theorem output_physical_injective {p : Placement} {s : Machine}
    {base address selector out returnTo : Address} (entry : Entry p s base address selector out returnTo)
    (i j : Nat) (hi : i < 32) (hj : j < 32) (neq : i ≠ j) :
    p.physical (out + BitVec.ofNat 64 i) ≠ p.physical (out + BitVec.ofNat 64 j) := by
  let within k hk := Libp2p.VarintPut.RISCV64.region_contains_offset
    (outputRegion out) entry.outputValid k hk
  intro physical
  have virtual := entry.invocation.boundary.distinctOutput _ _ (within i hi) (within j hj) physical
  change out + BitVec.ofNat 64 i = out + BitVec.ofNat 64 j at virtual
  have eq := congrArg (fun a : Address => a - out) virtual
  simp only [BitVec.add_comm out, BitVec.add_sub_cancel] at eq
  apply neq
  have sizes := congrArg BitVec.toNat eq
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega : j < 2^64)] using sizes

private theorem contiguous_output_word {p : Placement} {s : Machine}
    {base address selector out returnTo : Address} (entry : Entry p s base address selector out returnTo)
    (block i : Nat) (bound : block + 8 ≤ 32) (inside : i < 8) :
    p.physical (out + BitVec.ofNat 64 (block + i)) =
      p.physical (out + BitVec.ofNat 64 block) + BitVec.ofNat 64 i := by
  rw [← address_offset]
  exact entry.invocation.boundary.contiguousWord _ (by
    intro j hj
    rw [address_offset]
    exact Libp2p.VarintPut.RISCV64.region_contains_offset (outputRegion out) entry.outputValid _ (by change block + j < 32; omega))
    i inside

private theorem observes_word {p : Placement} {s : Machine}
    {base address selector out returnTo : Address} (entry : Entry p s base address selector out returnTo)
    (t : Machine) (value : Address) (block index : Nat) (bound : block + 8 ≤ 32) (inside : index < 8) :
    (p.view (patchWord t (p.physical (out + BitVec.ofNat 64 block)) value)).byteAt
      (out + BitVec.ofNat 64 (block + index)) = (value >>> (8 * index)).truncate 8 := by
  apply patchWord_view_index
  · exact inside
  · exact contiguous_output_word entry block index bound inside

private theorem observes_outside_word {p : Placement} {s : Machine}
    {base address selector out returnTo : Address} (entry : Entry p s base address selector out returnTo)
    (t : Machine) (value : Address) (block index : Nat) (bound : block + 8 ≤ 32) (inside : index < 32)
    (outside : index < block ∨ block + 8 ≤ index) :
    (p.view (patchWord t (p.physical (out + BitVec.ofNat 64 block)) value)).byteAt
      (out + BitVec.ofNat 64 index) = (p.view t).byteAt (out + BitVec.ofNat 64 index) := by
  apply patchWord_view_outside
  intro i hi
  rw [← contiguous_output_word entry block i bound hi]
  exact output_physical_injective entry _ _ (by omega) inside (by omega)

private theorem observes_clear {p : Placement} {s : Machine}
    {base address selector out returnTo : Address} (entry : Entry p s base address selector out returnTo)
    (index : Nat) (lo : 8 ≤ index) (hi : index < 32) :
    (p.view (clearMem p s out)).byteAt (out + BitVec.ofNat 64 index) = 0 := by
  let first := patchWord s (p.physical (out + 8#64)) 0
  let second := patchWord first (p.physical (out + 16#64)) 0
  change (p.view (patchWord second (p.physical (out + 24#64)) 0)).byteAt
    (out + BitVec.ofNat 64 index) = 0
  by_cases endBlock : 24 ≤ index
  · have h := observes_word entry second 0 24 (index - 24) (by decide) (by omega)
    rwa [Nat.add_sub_of_le endBlock, show (0 : Address) = 0#64 from rfl, BitVec.zero_ushiftRight] at h
  · rw [observes_outside_word entry second 0 24 index (by decide) hi (Or.inl (by omega))]
    by_cases middleBlock : 16 ≤ index
    · have h := observes_word entry first 0 16 (index - 16) (by decide) (by omega)
      rwa [Nat.add_sub_of_le middleBlock, show (0 : Address) = 0#64 from rfl, BitVec.zero_ushiftRight] at h
    · unfold second
      rw [observes_outside_word entry first 0 16 index (by decide) hi (Or.inl (by omega))]
      have h := observes_word entry s 0 8 (index - 8) (by decide) (by omega)
      rwa [Nat.add_sub_of_le lo, show (0 : Address) = 0#64 from rfl, BitVec.zero_ushiftRight] at h

private theorem bounded_payload (p : Placement) (s : Machine) (address selector : Address) :
    (payload p s address selector).length < 24 := by
  rw [payload_length]
  have bound (family select : Address) : endOffset family select - 8 < 24 := by
    by_cases h : family = (6 : Address) <;> by_cases tcp : select = (0 : Address) <;>
      simp only [endOffset, suffixOffset, portOffset, transportOffset, ipSize, transportSize, suffixSize, h, tcp,
        if_true, if_false] <;> decide
  apply bound

private theorem observes_payload {p : Placement} {s : Machine}
    {base address selector out returnTo : Address} (entry : Entry p s base address selector out returnTo)
    (i : Nat) (inside : i < 32) :
    let bytes := payload p s address selector
    let final := {s with mem := observationMemory p s address selector out}
    (p.view final).byteAt (out + BitVec.ofNat 64 i) =
      if i = 0 then BitVec.ofNat 8 bytes.length else
        if 8 ≤ i then bytes[i - 8]?.getD 0 else 0 := by
  let bytes := payload p s address selector
  have size : bytes.length < 24 := bounded_payload p s address selector
  let written := patchBytes p (clearMem p s out) (out + 8#64) bytes
  let word := BitVec.ofNat 64 bytes.length
  change (p.view {s with mem := observationMemory p s address selector out}).byteAt
    (out + BitVec.ofNat 64 i) = _
  rw [observation_payload]
  change (p.view (patchWord written (p.physical out) word)).byteAt (out + BitVec.ofNat 64 i) = _
  by_cases lengthWord : i < 8
  · have h := observes_word entry written word 0 i (by decide) lengthWord
    simp only [Nat.zero_add, BitVec.add_zero] at h
    rw [h]
    by_cases zero : i = 0
    · subst i
      simp only [if_true, Nat.mul_zero, BitVec.ushiftRight_zero]
      apply BitVec.eq_of_toNat_eq
      change bytes.length % (2^64) % (2^8) = bytes.length % (2^8)
      rw [Nat.mod_eq_of_lt (by omega : bytes.length < 2 ^ 64)]
    · rw [if_neg zero, if_neg (show ¬ 8 ≤ i by omega)]
      apply BitVec.eq_of_toNat_eq
      have hi : bytes.length < 2 ^ (8 * i) := by
        have lower := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ 8 * i by omega)
        exact Nat.lt_of_lt_of_le (show bytes.length < 2^8 by omega) lower
      change ((bytes.length % (2 ^ 64)) >>> (8 * i)) % (2^8) = 0
      rw [Nat.mod_eq_of_lt (by omega : bytes.length < 2 ^ 64), Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hi]
  · have past : 8 ≤ i := by omega
    have nzero : i ≠ 0 := by omega
    rw [if_neg nzero, if_pos past]
    rw [show p.physical out = p.physical (out + BitVec.ofNat 64 0) from
      congrArg p.physical (BitVec.add_zero out).symm]
    rw [observes_outside_word entry written word 0 i (by decide) inside (Or.inr past)]
    have offset (j : Nat) : out + 8#64 + BitVec.ofNat 64 j = out + BitVec.ofNat 64 (8 + j) :=
      address_offset out 8 j
    by_cases inBytes : i - 8 < bytes.length
    · have query : out + BitVec.ofNat 64 i = out + 8#64 + BitVec.ofNat 64 (i - 8) := by
        rw [offset, Nat.add_sub_of_le past]
      rw [List.getElem?_eq_getElem inBytes, Option.getD_some, query]
      apply Libp2p.VarintPut.RISCV64.patchBytes_view_index
      intro j k hj hk different
      rw [offset, offset]
      exact output_physical_injective entry _ _ (by omega) (by omega) (by omega)
    · rw [List.getElem?_eq_none (by omega : bytes.length ≤ i - 8), Option.getD_none]
      rw [patchBytes_view_outside]
      · exact observes_clear entry i past inside
      · intro j hj
        rw [offset]
        exact output_physical_injective entry _ _ (by omega) inside (by omega)

private theorem ipSize_eq_width (family : Address) : ipSize family = ipWidth (decide (family = (6 : Address))) := by
  by_cases h : family = (6 : Address)
  · simp only [ipSize, ipWidth, if_pos h, decide_eq_true h, if_true]
  · simp only [ipSize, ipWidth, if_neg h, decide_eq_false h, Bool.false_eq_true, if_false]

def referenceOutput (p : Placement) (s : Machine) (input selector : Address) : List Nat :=
  let ipv6 := decide (mappedBytes (p.view s) input 8 = (6 : Address))
  let quic := decide (mappedBytes (p.view s) selector 8 ≠ (0 : Address))
  let ip := (octets p s (input + 16#64) (ipSize (mappedBytes (p.view s) input 8))).map UInt8.ofBitVec
  let port := UInt16.ofBitVec ((mappedBytes (p.view s) (input + 8#64) 8).truncate 16)
  let bytes := Multiformats.Multiaddr.toBytes (Libp2p.Observed.address ipv6 quic ip port (by
    rw [List.length_map, octets_length]
    apply ipSize_eq_width))
  bytes.length :: (List.replicate 7 0 ++ bytes ++ List.replicate (24 - bytes.length) 0)

private theorem port_high (p : Address) :
    ((p >>> 8).truncate 8).toNat = ((UInt16.ofBitVec (p.truncate 16) >>> 8).toUInt8).toNat := by
  apply congrArg BitVec.toNat
  change (p >>> 8).setWidth 8 = ((p.setWidth 16) >>> 8).setWidth 8
  simp only [BitVec.setWidth_ushiftRight_eq_extractLsb]
  rw [BitVec.extractLsb'_setWidth_of_le (by decide : 8 + 8 ≤ 16)]

private theorem port_low (p : Address) :
    (p.truncate 8).toNat = (UInt16.ofBitVec (p.truncate 16)).toUInt8.toNat := by
  apply congrArg BitVec.toNat
  change p.truncate 8 = (p.truncate 16).truncate 8
  apply BitVec.eq_of_toNat_eq
  change p.toNat % (2^8) = p.toNat % (2^16) % (2^8)
  rw [Nat.mod_mod_of_dvd _ (by decide : 2^8 ∣ 2^16)]

private theorem reference_word_layout (family select port : Address) (ip : List (BitVec 8)) :
    (([ipTag family] ++ ip ++ transportPayload select ++ portPayload port ++ suffixPayload select).map BitVec.toNat) =
      wire (decide (family = (6 : Address))) (decide (select ≠ (0 : Address)))
        (ip.map UInt8.ofBitVec) (UInt16.ofBitVec (port.truncate 16)) := by
  unfold wire
  have sameIP : (ip.map UInt8.ofBitVec).map UInt8.toNat = ip.map BitVec.toNat := by
    rw [List.map_map]
    rfl
  have tag : [ipTag family].map BitVec.toNat = (if decide (family = (6 : Address)) then [41] else [4]) := by
    by_cases h : family = (6 : Address)
    · rw [ipTag, if_pos h, decide_eq_true h]
      rfl
    · rw [ipTag, if_neg h, decide_eq_false h]
      rfl
  have transport : (transportPayload select).map BitVec.toNat =
      (if decide (select ≠ (0 : Address)) then [145, 2] else [6]) := by
    by_cases h : select = (0 : Address)
    · rw [transportPayload, if_pos h, decide_eq_false (not_not_intro h)]
      rfl
    · rw [transportPayload, if_neg h, decide_eq_true h]
      rfl
  have suffix : (suffixPayload select).map BitVec.toNat =
      (if decide (select ≠ (0 : Address)) then [205, 3] else []) := by
    by_cases h : select = (0 : Address)
    · rw [suffixPayload, if_pos h, decide_eq_false (not_not_intro h)]
      rfl
    · rw [suffixPayload, if_neg h, decide_eq_true h]
      rfl
  have portBytes' : (portPayload port).map BitVec.toNat = portBytes (UInt16.ofBitVec (port.truncate 16)) := by
    change [(port >>> 8).truncate 8 |>.toNat, (port.truncate 8).toNat] = _
    rw [port_high, port_low]
    rfl
  simp only [List.map_append, tag, sameIP, transport, suffix, portBytes']

theorem reference_layout (p : Placement) (s : Machine) (address selector : Address) :
    referenceOutput p s address selector =
      let bytes := payload p s address selector
      bytes.length :: (List.replicate 7 0 ++ bytes.map BitVec.toNat ++ List.replicate (24 - bytes.length) 0) := by
  unfold referenceOutput
  dsimp only
  rw [← wire_eq_toBytes, ← reference_word_layout, List.length_map]
  rfl

def bufferBytes (p : Placement) (s : Machine) (out : Address) : List Nat :=
  (List.range 32).map (fun i => ((p.view s).byteAt (out + BitVec.ofNat 64 i)).toNat)

private theorem payload_layout_index (bytes : List (BitVec 8)) (size : bytes.length < 24) (i : Nat)
    (hi : i < 32) :
    (bytes.length :: (List.replicate 7 0 ++ bytes.map BitVec.toNat ++ List.replicate (24 - bytes.length) 0))[i]? =
     some ((if i = 0 then BitVec.ofNat 8 bytes.length else
       if 8 ≤ i then bytes[i - 8]?.getD 0 else 0 : BitVec 8).toNat) := by
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, if_true, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bytes.length < 2^8)]
  | succ i =>
    rw [List.getElem?_cons_succ, if_neg (by omega : i+1 ≠ 0)]
    rw [List.append_assoc]
    by_cases h : i < 7
    · rw [if_neg (show ¬8 ≤ i+1 by omega), List.getElem?_append_left]
      · exact List.getElem?_replicate_of_lt h
      · simpa using h
    · rw [if_pos (show 8 ≤ i+1 by omega)]
      rw [List.getElem?_append_right (by simpa using (show 7 ≤ i by omega))]
      simp only [List.length_replicate]
      have same : i + 1 - 8 = i - 7 := by omega
      rw [same]
      by_cases inBytes : i-7 < bytes.length
      · rw [List.getElem?_append_left (by simpa using inBytes),
          List.getElem?_map, List.getElem?_eq_getElem inBytes]
        rfl
      · rw [List.getElem?_append_right (by simp only [List.length_map]; omega),
          List.getElem?_eq_none (show bytes.length ≤ i-7 by omega), Option.getD_none]
        exact List.getElem?_replicate_of_lt (by simp only [List.length_map]; omega)

theorem final_buffer {p : Placement} {s t : Machine} {base address selector out returnTo : Address}
    (entry : Entry p s base address selector out returnTo) (memory : t.mem = observationMemory p s address selector out) :
    bufferBytes p t out = referenceOutput p s address selector := by
  rw [reference_layout]
  let bytes := payload p s address selector
  have size : bytes.length < 24 := bounded_payload p s address selector
  apply List.ext_getElem?
  intro i
  by_cases inOutput : i < 32
  · rw [bufferBytes, List.getElem?_map, List.getElem?_range inOutput, Option.map_some,
      payload_layout_index bytes size i inOutput]
    apply congrArg some
    apply congrArg BitVec.toNat
    have h := observes_payload entry i inOutput
    change (t.mem[(p.physical (out + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
    rw [memory]
    exact h
  · rw [bufferBytes, List.getElem?_map, List.getElem?_eq_none (by simpa using (show 32 ≤ i by omega) : (List.range 32).length ≤ i), Option.map_none]
    symm
    apply List.getElem?_eq_none
    simp only [List.length_cons, List.length_append, List.length_replicate, List.length_map]
    change 7 + bytes.length + (24 - bytes.length) + 1 ≤ i
    omega

theorem baseline {p : Placement} {s : Machine} {base address selector out returnTo : Address}
    (entry : Entry p s base address selector out returnTo) :
    ∃ final steps, FirstReturn base returnTo s steps final ∧ steps.length ≤ 135 ∧
      steps = callPath (mappedBytes (p.view s) address 8) (mappedBytes (p.view s) selector 8) ∧ Frame p (outputRegion out) s final ∧ final.regs.get? .PC = some returnTo ∧
      ArgumentReg.x10.read final = some 0 ∧ bufferBytes p final out = referenceOutput p s address selector := by
  obtain ⟨final, steps, run, bound, path, frame, ret, status, mem⟩ := actual_first_return entry
  exact ⟨final, steps, run, bound, path, frame, ret, status, final_buffer entry mem⟩

theorem buffer_peerWrites {p : Placement} {s : Machine} {base address selector out returnTo : Address}
    (entry : Entry p s base address selector out returnTo) (t : Machine)
    (writes : List (Address × BitVec 8))
    (safe : PeerWrites (PeerSafe p base (inputRegions address selector) (outputRegion out)) writes) :
    bufferBytes p (Libp2p.VarintPut.RISCV64.applyPeerWrites t writes) out = bufferBytes p t out := by
  unfold bufferBytes
  apply List.map_congr_left
  intro i member
  have inside := Libp2p.VarintPut.RISCV64.region_contains_offset (outputRegion out) entry.outputValid i
    (List.mem_range.mp member)
  have unchanged := Libp2p.VarintPut.RISCV64.mappedBytes_peers p t (out + BitVec.ofNat 64 i) 1 writes (by
    intro w m j hj
    have zero : j = 0 := by omega
    subst j
    simpa using (safe w m).2.2.2 _ inside)
  exact congrArg BitVec.toNat unchanged

theorem scheduled_baseline {p : Placement} {s : Machine} {base address selector out returnTo : Address}
    (entry : Entry p s base address selector out returnTo)
    (slots : List (List (Address × BitVec 8)))
    (size : slots.length = (callPath (mappedBytes (p.view s) address 8) (mappedBytes (p.view s) selector 8)).length + 1)
    (safe : PeerWrites (PeerSafe p base (inputRegions address selector) (outputRegion out)) slots.flatten) :
    ∃ serial final steps, FirstReturn base returnTo s steps serial ∧ steps.length ≤ 135 ∧
      steps = callPath (mappedBytes (p.view s) address 8) (mappedBytes (p.view s) selector 8) ∧
      Interleaves base returnTo (PeerSafe p base (inputRegions address selector) (outputRegion out)) s steps final ∧
      final = Libp2p.VarintPut.RISCV64.applyPeerWrites serial slots.flatten ∧
      final.regs.get? .PC = some returnTo ∧ ArgumentReg.x10.read final = some 0 ∧
      bufferBytes p final out = referenceOutput p s address selector := by
  obtain ⟨serial, steps, run, bound, path, _, returned, status, mem⟩ := actual_closed_replay entry
  have schedule := run.schedule returned entry.returnOutside slots (by rwa [path]) safe
  refine ⟨serial, _, steps, run.serial.first_return returned entry.returnOutside, bound, path, schedule, rfl, ?_, ?_, ?_⟩
  · simpa only [Libp2p.VarintPut.RISCV64.applyPeerWrites_regs] using returned
  · simpa only [ArgumentReg.read, Libp2p.VarintPut.RISCV64.applyPeerWrites_regs] using status
  · rw [buffer_peerWrites entry serial _ safe]
    exact final_buffer entry mem

#print axioms scheduled_baseline

#print axioms baseline

#print axioms observes_payload

#print axioms observes_clear

#print axioms observation_payload

end Libp2p.Observed.RISCV64
