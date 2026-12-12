import Models.DecayRISCV64

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Libp2p.YamuxHeader.RISCV64 (encodingAt decodeAt)

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : Machine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

private theorem run_decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pause_enabled (m : Machine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem mul_low (m : Machine) :
    (encdec_mul_op_backwards (Sail.BitVec.extractLsb (0x026282b3 : BitVec 32) 14 12)).run m = .ok
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed } m := rfl

private theorem mul_high (m : Machine) :
    (encdec_mul_op_backwards (Sail.BitVec.extractLsb (0x0262be33 : BitVec 32) 14 12)).run m = .ok
      { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned } m := rfl

private theorem csr_set (m : Machine) :
    (encdec_csrop_backwards (Sail.BitVec.extractLsb (0x0018a073 : BitVec 32) 13 12)).run m =
      .ok .CSRRS m := rfl

set_option linter.unusedVariables false
set_option maxRecDepth 1000000
set_option maxHeartbeats 60000000
set_option linter.unusedSimpArgs false

private theorem decode_group0 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (multiplyEnabled : (currentlyEnabled .Ext_M).run m = .ok true m)
    {multiplySubset : Bool}
    (multiplyOnly : (currentlyEnabled .Ext_Zmmul).run m = .ok multiplySubset m)
    (csrEnabled : (currentlyEnabled .Ext_Zicsr).run m = .ok true m)
    {site : Site}
    (member : site ∈ sites0) : site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites0, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, multiplyEnabled, multiplyOnly, csrEnabled, mul_low, mul_high, csr_set, pause_enabled, ↓reduceIte]
    try rfl

private theorem decode_group1 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (multiplyEnabled : (currentlyEnabled .Ext_M).run m = .ok true m)
    {multiplySubset : Bool}
    (multiplyOnly : (currentlyEnabled .Ext_Zmmul).run m = .ok multiplySubset m)
    (csrEnabled : (currentlyEnabled .Ext_Zicsr).run m = .ok true m)
    {site : Site}
    (member : site ∈ sites1) : site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites1, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, multiplyEnabled, multiplyOnly, csrEnabled, mul_low, mul_high, csr_set, pause_enabled, ↓reduceIte]
    try rfl

private theorem decode_group2 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (multiplyEnabled : (currentlyEnabled .Ext_M).run m = .ok true m)
    {multiplySubset : Bool}
    (multiplyOnly : (currentlyEnabled .Ext_Zmmul).run m = .ok multiplySubset m)
    (csrEnabled : (currentlyEnabled .Ext_Zicsr).run m = .ok true m)
    {site : Site}
    (member : site ∈ sites2) : site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites2, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, multiplyEnabled, multiplyOnly, csrEnabled, mul_low, mul_high, csr_set, pause_enabled, ↓reduceIte]
    try rfl

private theorem decode_group3 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (multiplyEnabled : (currentlyEnabled .Ext_M).run m = .ok true m)
    {multiplySubset : Bool}
    (multiplyOnly : (currentlyEnabled .Ext_Zmmul).run m = .ok multiplySubset m)
    (csrEnabled : (currentlyEnabled .Ext_Zicsr).run m = .ok true m)
    {site : Site}
    (member : site ∈ sites3) : site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites3, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, multiplyEnabled, multiplyOnly, csrEnabled, mul_low, mul_high, csr_set, pause_enabled, ↓reduceIte]
    try rfl

private theorem decode_group4 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (multiplyEnabled : (currentlyEnabled .Ext_M).run m = .ok true m)
    {multiplySubset : Bool}
    (multiplyOnly : (currentlyEnabled .Ext_Zmmul).run m = .ok multiplySubset m)
    (csrEnabled : (currentlyEnabled .Ext_Zicsr).run m = .ok true m)
    {site : Site}
    (member : site ∈ sites4) : site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites4, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, multiplyEnabled, multiplyOnly, csrEnabled, mul_low, mul_high, csr_set, pause_enabled, ↓reduceIte]
    try rfl

private theorem decode_group5 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (multiplyEnabled : (currentlyEnabled .Ext_M).run m = .ok true m)
    {multiplySubset : Bool}
    (multiplyOnly : (currentlyEnabled .Ext_Zmmul).run m = .ok multiplySubset m)
    (csrEnabled : (currentlyEnabled .Ext_Zicsr).run m = .ok true m)
    {site : Site}
    (member : site ∈ sites5) : site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites5, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, multiplyEnabled, multiplyOnly, csrEnabled, mul_low, mul_high, csr_set, pause_enabled, ↓reduceIte]
    try rfl

private theorem decode_group6 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (multiplyEnabled : (currentlyEnabled .Ext_M).run m = .ok true m)
    {multiplySubset : Bool}
    (multiplyOnly : (currentlyEnabled .Ext_Zmmul).run m = .ok multiplySubset m)
    (csrEnabled : (currentlyEnabled .Ext_Zicsr).run m = .ok true m)
    {site : Site}
    (member : site ∈ sites6) : site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites6, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, multiplyEnabled, multiplyOnly, csrEnabled, mul_low, mul_high, csr_set, pause_enabled, ↓reduceIte]
    try rfl

private theorem decode_group7 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (multiplyEnabled : (currentlyEnabled .Ext_M).run m = .ok true m)
    {multiplySubset : Bool}
    (multiplyOnly : (currentlyEnabled .Ext_Zmmul).run m = .ok multiplySubset m)
    (csrEnabled : (currentlyEnabled .Ext_Zicsr).run m = .ok true m)
    {site : Site}
    (member : site ∈ sites7) : site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites7, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, multiplyEnabled, multiplyOnly, csrEnabled, mul_low, mul_high, csr_set, pause_enabled, ↓reduceIte]
    try rfl

private theorem decode_group8 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (multiplyEnabled : (currentlyEnabled .Ext_M).run m = .ok true m)
    {multiplySubset : Bool}
    (multiplyOnly : (currentlyEnabled .Ext_Zmmul).run m = .ok multiplySubset m)
    (csrEnabled : (currentlyEnabled .Ext_Zicsr).run m = .ok true m)
    {site : Site}
    (member : site ∈ sites8) : site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites8, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, multiplyEnabled, multiplyOnly, csrEnabled, mul_low, mul_high, csr_set, pause_enabled, ↓reduceIte]
    try rfl

private theorem decode_group9 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (multiplyEnabled : (currentlyEnabled .Ext_M).run m = .ok true m)
    {multiplySubset : Bool}
    (multiplyOnly : (currentlyEnabled .Ext_Zmmul).run m = .ok multiplySubset m)
    (csrEnabled : (currentlyEnabled .Ext_Zicsr).run m = .ok true m)
    {site : Site}
    (member : site ∈ sites9) : site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites9, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, multiplyEnabled, multiplyOnly, csrEnabled, mul_low, mul_high, csr_set, pause_enabled, ↓reduceIte]
    try rfl

private theorem decode_group10 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (multiplyEnabled : (currentlyEnabled .Ext_M).run m = .ok true m)
    {multiplySubset : Bool}
    (multiplyOnly : (currentlyEnabled .Ext_Zmmul).run m = .ok multiplySubset m)
    (csrEnabled : (currentlyEnabled .Ext_Zicsr).run m = .ok true m)
    {site : Site}
    (member : site ∈ sites10) : site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites10, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, multiplyEnabled, multiplyOnly, csrEnabled, mul_low, mul_high, csr_set, pause_enabled, ↓reduceIte]
    try rfl

private theorem decode_group11 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (multiplyEnabled : (currentlyEnabled .Ext_M).run m = .ok true m)
    {multiplySubset : Bool}
    (multiplyOnly : (currentlyEnabled .Ext_Zmmul).run m = .ok multiplySubset m)
    (csrEnabled : (currentlyEnabled .Ext_Zicsr).run m = .ok true m)
    {site : Site}
    (member : site ∈ sites11) : site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites11, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, multiplyEnabled, multiplyOnly, csrEnabled, mul_low, mul_high, csr_set, pause_enabled, ↓reduceIte]
    try rfl

private theorem decode_group12 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (multiplyEnabled : (currentlyEnabled .Ext_M).run m = .ok true m)
    {multiplySubset : Bool}
    (multiplyOnly : (currentlyEnabled .Ext_Zmmul).run m = .ok multiplySubset m)
    (csrEnabled : (currentlyEnabled .Ext_Zicsr).run m = .ok true m)
    {site : Site}
    (member : site ∈ sites12) : site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites12, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  all_goals
    simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, multiplyEnabled, multiplyOnly, csrEnabled, mul_low, mul_high, csr_set, pause_enabled, ↓reduceIte]
    try rfl

theorem decoded_with_extensions (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (multiplyEnabled : (currentlyEnabled .Ext_M).run m = .ok true m)
    {multiplySubset : Bool}
    (multiplyOnly : (currentlyEnabled .Ext_Zmmul).run m = .ok multiplySubset m)
    (csrEnabled : (currentlyEnabled .Ext_Zicsr).run m = .ok true m)
    {site : Site}
    (member : site ∈ sites) : site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites, List.append_assoc, List.mem_append] at member
  rcases member with g0 | g1 | g2 | g3 | g4 | g5 | g6 | g7 | g8 | g9 | g10 | g11 | g12
  · exact decode_group0 m compressed landingPads multiplyEnabled multiplyOnly csrEnabled g0
  · exact decode_group1 m compressed landingPads multiplyEnabled multiplyOnly csrEnabled g1
  · exact decode_group2 m compressed landingPads multiplyEnabled multiplyOnly csrEnabled g2
  · exact decode_group3 m compressed landingPads multiplyEnabled multiplyOnly csrEnabled g3
  · exact decode_group4 m compressed landingPads multiplyEnabled multiplyOnly csrEnabled g4
  · exact decode_group5 m compressed landingPads multiplyEnabled multiplyOnly csrEnabled g5
  · exact decode_group6 m compressed landingPads multiplyEnabled multiplyOnly csrEnabled g6
  · exact decode_group7 m compressed landingPads multiplyEnabled multiplyOnly csrEnabled g7
  · exact decode_group8 m compressed landingPads multiplyEnabled multiplyOnly csrEnabled g8
  · exact decode_group9 m compressed landingPads multiplyEnabled multiplyOnly csrEnabled g9
  · exact decode_group10 m compressed landingPads multiplyEnabled multiplyOnly csrEnabled g10
  · exact decode_group11 m compressed landingPads multiplyEnabled multiplyOnly csrEnabled g11
  · exact decode_group12 m compressed landingPads multiplyEnabled multiplyOnly csrEnabled g12

/-- All decoded sites start at the stated byte offset in the exact image. -/
private theorem offsets_match :
    sites.map (fun site => encodingAt (image.map (fun byte => BitVec.ofNat 8 byte.toNat)) site.offset) =
      sites.map (fun site => some site.encoding) := by
  decide +kernel

theorem decode_image (bytes : List (BitVec 8)) (m : Machine)
    (same : bytes = image.map (fun byte => BitVec.ofNat 8 byte.toNat))
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (multiplyEnabled : (currentlyEnabled .Ext_M).run m = .ok true m)
    {multiplySubset : Bool}
    (multiplyOnly : (currentlyEnabled .Ext_Zmmul).run m = .ok multiplySubset m)
    (csrEnabled : (currentlyEnabled .Ext_Zicsr).run m = .ok true m)
    {site : Site} (member : site ∈ sites) :
    decodeAt bytes site.offset m = some (site.encoding.width, .ok site.instr m) := by
  obtain ⟨n, bound, location⟩ := List.getElem_of_mem member
  have atIndex := congrArg (fun slots : List (Option YamuxHeader.RISCV64.Encoding) => slots[n]?) offsets_match
  simp only [List.getElem?_map, List.getElem?_eq_getElem bound, Option.map_some, location, Option.some.injEq] at atIndex
  unfold decodeAt
  rw [same, atIndex]
  simp only [Option.map_some, decoded_with_extensions m compressed landingPads multiplyEnabled multiplyOnly
    csrEnabled member]

end Libp2p.Decay.RISCV64
