import Proofs.OnAppScoreX86_64Footprint
import Proofs.OnAppScoreX86_64Public

namespace Libp2p.OnAppScore.X86_64

open X86

variable [placement : Placement] [peerPlacement : Peer.X86_64.Placement]

set_option maxRecDepth 14000 in
theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s extent g e
    exact ⟨finalState base s g, (serial e).1, reference e⟩
  · intro base s extent g e
    obtain ⟨run,pc,sp,live,_,_⟩ := serial e
    exact ⟨finalState base s g,run,pc,sp,live,(effects e).2.2⟩
  · intro base s extent g e
    exact ⟨finalState base s g,(serial e).1,outside e,fun _ here _ _ _ seen => footprint e here seen⟩
  · intro base s extent g e
    obtain ⟨run,pc,_,_,_,_⟩ := serial e
    refine ⟨finalState base s g,run,pc,?_,fun _ other => other.unique e run⟩
    intro event found returned
    rcases run.location found with handler | peer | slot
    · exact e.returnOutside.1 (returned ▸ handler)
    · exact e.returnOutside.2.1 (returned ▸ peer)
    · exact e.returnOutside.2.2 (returned ▸ slot)
  · intro base s extent g e slots size permitted data
    have path := (serial e).1
    exact ⟨finalState base s g,path,reference e,path.schedule slots size fun w h =>
      ⟨(permitted w h).2,data w h⟩⟩
  · intro base s t extent g es et node input sp word header
    exact ⟨finalState base s g,finalState base t g,(serial es).1,(serial et).1,
      public_trace es et node input sp word header⟩
  · intro base s extent g e
    exact ⟨finalState base s g,(serial e).1,reference e,(effects e).2.1⟩
  · refine ⟨rfl, Peer.X86_64.equal.timing, ?_⟩
    intro base s extent g e
    refine ⟨finalState base s g,(serial e).1,?_⟩
    unfold fullTrace setupTrace tailTrace
    by_cases miss : result s g = 0
    · rw [if_pos miss,if_pos miss]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [if_neg miss,if_neg miss]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  · intro base s extent g e
    exact ⟨finalState base s g,(serial e).1,(effects e).1,(effects e).2.1⟩

#print axioms equal

end Libp2p.OnAppScore.X86_64
