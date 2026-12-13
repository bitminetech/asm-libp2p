import Models.BehaviourPenaltyRISCV64

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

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

private theorem run_decode_csrrs (m : Machine) :
    (encdec_csrop_backwards 2#2).run m = .ok .CSRRS m := rfl

private theorem csrOpBits :
    Sail.BitVec.extractLsb (0x00162073 : BitVec 32) 13 12 = 2#2 := rfl

private theorem decodePart0 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (csrs : (currentlyEnabled .Ext_Zicsr).run m = .ok true m)
    (site : Nat × Encoding × instruction) (member : site ∈ sites0) :
    site.2.1.decode.run m = .ok site.2.2 m := by
  simp only [sites0, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, pause_enabled, csrs, csrOpBits, run_decode_csrrs, ↓reduceIte]
    try rfl

private theorem decodePart1 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (csrs : (currentlyEnabled .Ext_Zicsr).run m = .ok true m)
    (site : Nat × Encoding × instruction) (member : site ∈ sites1) :
    site.2.1.decode.run m = .ok site.2.2 m := by
  simp only [sites1, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, pause_enabled, csrs, csrOpBits, run_decode_csrrs, ↓reduceIte]
    try rfl

private theorem decodePart2 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (csrs : (currentlyEnabled .Ext_Zicsr).run m = .ok true m)
    (site : Nat × Encoding × instruction) (member : site ∈ sites2) :
    site.2.1.decode.run m = .ok site.2.2 m := by
  simp only [sites2, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, pause_enabled, csrs, csrOpBits, run_decode_csrrs, ↓reduceIte]
    try rfl

private theorem decodePart3 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (csrs : (currentlyEnabled .Ext_Zicsr).run m = .ok true m)
    (site : Nat × Encoding × instruction) (member : site ∈ sites3) :
    site.2.1.decode.run m = .ok site.2.2 m := by
  simp only [sites3, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, pause_enabled, csrs, csrOpBits, run_decode_csrrs, ↓reduceIte]
    try rfl

private theorem decodePart4 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (csrs : (currentlyEnabled .Ext_Zicsr).run m = .ok true m)
    (site : Nat × Encoding × instruction) (member : site ∈ sites4) :
    site.2.1.decode.run m = .ok site.2.2 m := by
  simp only [sites4, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, pause_enabled, csrs, csrOpBits, run_decode_csrrs, ↓reduceIte]
    try rfl

private theorem decodePart5 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (csrs : (currentlyEnabled .Ext_Zicsr).run m = .ok true m)
    (site : Nat × Encoding × instruction) (member : site ∈ sites5) :
    site.2.1.decode.run m = .ok site.2.2 m := by
  simp only [sites5, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, pause_enabled, csrs, csrOpBits, run_decode_csrrs, ↓reduceIte]
    try rfl

private theorem decodePart6 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (csrs : (currentlyEnabled .Ext_Zicsr).run m = .ok true m)
    (site : Nat × Encoding × instruction) (member : site ∈ sites6) :
    site.2.1.decode.run m = .ok site.2.2 m := by
  simp only [sites6, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, pause_enabled, csrs, csrOpBits, run_decode_csrrs, ↓reduceIte]
    try rfl

private theorem decodePart7 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (csrs : (currentlyEnabled .Ext_Zicsr).run m = .ok true m)
    (site : Nat × Encoding × instruction) (member : site ∈ sites7) :
    site.2.1.decode.run m = .ok site.2.2 m := by
  simp only [sites7, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, pause_enabled, csrs, csrOpBits, run_decode_csrrs, ↓reduceIte]
    try rfl

private theorem decodePart8 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (csrs : (currentlyEnabled .Ext_Zicsr).run m = .ok true m)
    (site : Nat × Encoding × instruction) (member : site ∈ sites8) :
    site.2.1.decode.run m = .ok site.2.2 m := by
  simp only [sites8, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, pause_enabled, csrs, csrOpBits, run_decode_csrrs, ↓reduceIte]
    try rfl

private theorem decodePart9 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (csrs : (currentlyEnabled .Ext_Zicsr).run m = .ok true m)
    (site : Nat × Encoding × instruction) (member : site ∈ sites9) :
    site.2.1.decode.run m = .ok site.2.2 m := by
  simp only [sites9, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  all_goals
    simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, pause_enabled, csrs, csrOpBits, run_decode_csrrs, ↓reduceIte]
    try rfl

theorem decodeSites (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (csrs : (currentlyEnabled .Ext_Zicsr).run m = .ok true m)
    (site : Nat × Encoding × instruction) (member : site ∈ sites) :
    site.2.1.decode.run m = .ok site.2.2 m := by
  simp only [sites, List.mem_append] at member
  rcases member with (((((((((m0 | m1) | m2) | m3) | m4) | m5) | m6) | m7) | m8) | m9)
  · exact decodePart0 m compressed landingPads csrs site m0
  · exact decodePart1 m compressed landingPads csrs site m1
  · exact decodePart2 m compressed landingPads csrs site m2
  · exact decodePart3 m compressed landingPads csrs site m3
  · exact decodePart4 m compressed landingPads csrs site m4
  · exact decodePart5 m compressed landingPads csrs site m5
  · exact decodePart6 m compressed landingPads csrs site m6
  · exact decodePart7 m compressed landingPads csrs site m7
  · exact decodePart8 m compressed landingPads csrs site m8
  · exact decodePart9 m compressed landingPads csrs site m9

end Libp2p.BehaviourPenalty.RISCV64
