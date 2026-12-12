import Proofs.OnAppScoreARM64Properties

namespace Libp2p.OnAppScore.ARM64

open Arm64
open VarintLength.ARM64 (ambient)

variable [placement : Placement] [peerPlacement : Peer.ARM64.Placement]

set_option maxRecDepth 12000 in
theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s extent g e
    exact ⟨finalState base s g, serial e, reference e⟩
  · intro base s extent g e
    refine ⟨finalState base s g, serial e, rfl, rfl, ?_, preserved e⟩
    change (ambient (finalState base s g)).status = (ambient s).status
    exact congrArg State.status (effectsExact e).2
  · intro base s extent g e
    exact ⟨finalState base s g, serial e, outside e, permissions e,
      fun _ h _ _ _ seen => footprint e h seen⟩
  · intro base s extent g e
    have path := serial e
    refine ⟨finalState base s g, path, rfl, ?_, fun _ other => deterministic e other path⟩
    intro event member equalPC
    rcases retire_pc path member with wrapper | peer | slot
    · exact e.returnOutside.1 (equalPC ▸ wrapper)
    · exact e.returnOutside.2.1 (equalPC ▸ peer)
    · exact e.returnOutside.2.2 (equalPC ▸ slot)
  · intro base s extent g e slots size _ apart
    have path := serial e
    exact ⟨finalState base s g, path, reference e, path.schedule slots size apart⟩
  · intro base s t extent g es et state arg sp word record
    exact ⟨finalState base s g, finalState base t g, serial es, serial et,
      public_trace es et state arg sp word record⟩
  · intro base s extent g e
    exact ⟨finalState base s g, serial e, reference e, (effectsExact e).2⟩
  · refine ⟨rfl, Peer.ARM64.equal.timing, ?_⟩
    intro base s extent g e
    refine ⟨finalState base s g, serial e, ?_⟩
    unfold fullTrace tailTrace setupTrace
    by_cases hit : result s g = 0
    · rw [if_pos hit, if_pos hit]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [if_neg hit, if_neg hit]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  · intro base s extent g e
    exact ⟨finalState base s g, serial e, effectsExact e⟩

#print axioms equal

end Libp2p.OnAppScore.ARM64
