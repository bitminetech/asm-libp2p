import Requirements.CheckEventARM64Equal
import Proofs.CheckEventARM64Complete

namespace Libp2p.CheckEvent.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false


theorem publicTrace : PublicTraceClaim := by
  intro c s t e f
  obtain ⟨xs,u,left,_⟩ := verified e
  obtain ⟨ys,v,right,_⟩ := verified f
  cases left.1.unique (halt _ _) right.1
  exact ⟨xs,u,v,left,right⟩

theorem localTiming : instructions.all timingSafe = true := by decide +kernel

theorem equal : Discv5.Baseline.Equal requirements := by
  have value : ReferenceClaim := by
    intro c s e
    obtain ⟨xs,u,run,good⟩ := verified e
    exact ⟨xs,u,run,good.1⟩
  have abi : ABIClaim := by
    intro c s e
    obtain ⟨xs,u,run,good⟩ := verified e
    exact ⟨xs,u,run,good.2.1⟩
  have memory : MemoryClaim := by
    refine ⟨CheckAddr.ARM64.equal,?_⟩
    intro c s e
    obtain ⟨xs,u,run,good⟩ := verified e
    exact ⟨xs,u,run,good.2.2⟩
  have term : TerminationClaim := by
    intro c s e
    obtain ⟨xs,u,run,_⟩ := verified e
    exact ⟨xs,u,run,bounded run,fun _ _ other => other.unique run⟩
  have disclosure : DisclosureClaim := by
    refine ⟨?_,publicTrace⟩
    intro c s e
    obtain ⟨xs,u,run,good⟩ := verified e
    exact ⟨xs,u,run,good.1,good.2.2⟩
  have effects : EffectsClaim := by
    intro c s e
    obtain ⟨xs,u,run,good⟩ := verified e
    exact ⟨xs,u,run,good⟩
  exact ⟨value,abi,memory,term,⟨memory,effects⟩,publicTrace,disclosure,
    ⟨localTiming,CheckAddr.ARM64.equal.timing,publicTrace⟩,effects⟩

#print axioms equal

end Libp2p.CheckEvent.ARM64
