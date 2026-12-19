import Requirements.CheckEventX86_64Equal
import Proofs.CheckEventX86_64Complete

namespace Libp2p.CheckEvent.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false


theorem publicTrace : PublicTraceClaim := by
  intro r r' c s t e f
  obtain ⟨xs,u,left,_⟩ := verified e
  obtain ⟨ys,v,right,_⟩ := verified f
  cases left.1.unique (halt _ _) right.1
  exact ⟨xs,u,v,left,right⟩

theorem localTiming : instructions.all timingSafe = true := by decide +kernel

theorem equal : Discv5.Baseline.Equal requirements := by
  have value : ReferenceClaim := by
    intro r c s e
    obtain ⟨xs,u,run,good⟩ := verified e
    exact ⟨xs,u,run,good.1⟩
  have abi : ABIClaim := by
    intro r c s e
    obtain ⟨xs,u,run,good⟩ := verified e
    exact ⟨xs,u,run,good.2.1⟩
  have memory : MemoryClaim := by
    refine ⟨CheckAddr.X86_64.equal,?_⟩
    intro r c s e
    obtain ⟨xs,u,run,good⟩ := verified e
    exact ⟨xs,u,run,good.2.2⟩
  have term : TerminationClaim := by
    intro r c s e
    obtain ⟨xs,u,run,_⟩ := verified e
    exact ⟨xs,u,run,bounded run,fun _ _ other => other.unique run⟩
  have disclosure : DisclosureClaim := by
    refine ⟨?_,publicTrace⟩
    intro r c s e
    obtain ⟨xs,u,run,good⟩ := verified e
    exact ⟨xs,u,run,good.1,good.2.2⟩
  have effects : EffectsClaim := by
    intro r c s e
    obtain ⟨xs,u,run,good⟩ := verified e
    exact ⟨xs,u,run,good⟩
  exact ⟨value,abi,memory,term,⟨memory,effects⟩,publicTrace,disclosure,
    ⟨localTiming,CheckAddr.X86_64.equal.timing,publicTrace⟩,effects⟩

#print axioms equal

end Libp2p.CheckEvent.X86_64
