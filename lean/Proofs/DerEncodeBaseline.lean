import Requirements.DerEncodeBaseline

namespace Libp2p.DerEncode

open Discv5.Baseline
open Libp2p.DerContract (Profile)

theorem completed {profile : Profile} (m : Model profile)
    (status : Results m fun _ _ t => m.status t = 0)
    (output : Output m) (footprint : TraceFootprint m) (abi : Results m m.abi)
    (bounded : Bounded m) (exactTrace : TraceCorrect m)
    (callees : CallPreconditions m) (internal : Interaction m) :
    Equal (requirements m) := by
  have loading : Libp2p.DerContract.LoadPreserved profile := by
    intro load
    rw [load.callIdentity, load.entryIdentity, BitVec.add_assoc,
      BitVec.add_comm load.slide _, ← BitVec.add_assoc, load.linkedTarget]
  have rollback : Results m fun _ s t => m.status t ≠ 0 → m.before t = m.before s :=
    fun l s t es h run failed => (failed (status l s t es h run)).elim
  have independent : Independent m := by
    intro l s t l' s' t' es es' h h' eq run run'
    obtain ⟨_, _, word, bytes, _⟩ := output l s t es h run
    obtain ⟨_, _, word', bytes', _⟩ := output l' s' t' es' h' run'
    rw [← eq] at word' bytes'
    exact ⟨word.trans word'.symm, bytes.trans bytes'.symm⟩
  have traceEqual : PublicTrace m := by
    intro l s t l' s' t' trace trace' h h' eq run run'
    exact (exactTrace l s trace t h run).trans <| (congrArg m.exactTrace eq).trans <|
      (exactTrace l' s' trace' t' h' run').symm
  have timing : PublicTiming m := by
    intro charge l s t l' s' t' trace trace' h h' eq run run'
    rw [traceEqual l s t l' s' t' trace trace' h h' eq run run']
  have capacity : Results m fun _ _ t => m.status t ≠ 1 := by
    intro l s t es entry runs
    rw [status l s t es entry runs]
    decide
  exact ⟨⟨status,output,independent⟩,⟨loading,abi,callees⟩,⟨footprint,capacity⟩,bounded,
    ⟨footprint,internal,independent⟩,⟨exactTrace,traceEqual⟩,output,timing,⟨internal,rollback⟩⟩

end Libp2p.DerEncode
