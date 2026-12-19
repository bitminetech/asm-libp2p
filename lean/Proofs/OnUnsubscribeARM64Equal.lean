import Proofs.OnUnsubscribeARM64Bounds

namespace Libp2p.OnUnsubscribe.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {i j : Nat}

theorem equal : Discv5.Baseline.Equal requirements := by
  have value : ReferenceClaim := by
    intro c s e
    obtain ⟨tr,u,run,good,_⟩ := verified e
    exact ⟨tr,u,run,good.1⟩
  have abi : ABIClaim := by
    intro c s e
    obtain ⟨tr,u,run,good,_⟩ := verified e
    exact ⟨tr,u,run,good.2.1⟩
  have memory : MemoryClaim := by
    refine ⟨PruneTo.ARM64.equal,GSAnnounce.ARM64.equal,MeshRemove.ARM64.equal,?_⟩
    intro c s e
    obtain ⟨tr,u,run,good,_⟩ := verified e
    exact ⟨tr,u,run,good.2.2⟩
  have term : TerminationClaim := by
    intro c s e
    obtain ⟨tr,u,run,_⟩ := verified e
    exact ⟨tr,u,run,bounded e.1.geometry run,fun _ _ other => other.unique run⟩
  have disclosure : DisclosureClaim := by
    refine ⟨?_,publicTrace⟩
    intro c s e
    obtain ⟨tr,u,run,good,_⟩ := verified e
    exact ⟨tr,u,run,good.1,good.2.2⟩
  have effects : EffectsClaim := by
    intro c s e
    obtain ⟨tr,u,run,good,_⟩ := verified e
    exact ⟨tr,u,run,good⟩
  exact ⟨value,abi,memory,term,⟨memory,effects⟩,publicTrace,disclosure,
    ⟨localTiming,PruneTo.ARM64.equal.timing,GSAnnounce.ARM64.equal.timing,
      MeshRemove.ARM64.equal.timing,publicTrace⟩,effects⟩

#print axioms equal

end Libp2p.OnUnsubscribe.ARM64
