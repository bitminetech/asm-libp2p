import Proofs.ConnTeardownARM64Bounds

namespace Libp2p.ConnTeardown.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem equal : Discv5.Baseline.Equal requirements := by
  have value : ReferenceClaim := by
    intro c s e
    obtain ⟨tr,u,run,good⟩ := verified e
    exact ⟨tr,u,run,good.1⟩
  have abi : ABIClaim := by
    intro c s e
    obtain ⟨tr,u,run,good⟩ := verified e
    exact ⟨tr,u,run,good.2.1⟩
  have memory : MemoryClaim := by
    refine ⟨StreamKill.ARM64.equal, PeerOther.ARM64.equal, GossipPeerUp.ARM64.equal, PeerDown.ARM64.equal, ActionReserve.ARM64.equal, HeapFree.ARM64.equal,?_⟩
    intro c s e
    obtain ⟨tr,u,run,good⟩ := verified e
    exact ⟨tr,u,run,good.2.2⟩
  have term : TerminationClaim := by
    refine ⟨StreamKill.ARM64.equal.termination, PeerOther.ARM64.equal.termination, GossipPeerUp.ARM64.equal.termination, PeerDown.ARM64.equal.termination, ActionReserve.ARM64.equal.termination, HeapFree.ARM64.equal.termination,?_⟩
    intro c s e
    obtain ⟨tr,u,run,_⟩ := verified e
    exact ⟨tr,u,run,bounded e.1.geometry run,fun _ _ other => other.unique run⟩
  have disclosure : DisclosureClaim := by
    refine ⟨?_,publicTrace⟩
    intro c s e
    obtain ⟨tr,u,run,good⟩ := verified e
    exact ⟨tr,u,run,good.1,good.2.2⟩
  have effects : EffectsClaim := by
    intro c s e
    obtain ⟨tr,u,run,good⟩ := verified e
    exact ⟨tr,u,run,good⟩
  exact ⟨value,abi,memory,term,⟨memory,effects⟩,publicTrace,disclosure,
    ⟨localTiming,
      StreamKill.ARM64.equal.timing,
      PeerOther.ARM64.equal.timing,
      GossipPeerUp.ARM64.equal.timing,
      PeerDown.ARM64.equal.timing,
      ActionReserve.ARM64.equal.timing,
      HeapFree.ARM64.equal.timing,publicTrace⟩,effects⟩

#print axioms equal

end Libp2p.ConnTeardown.ARM64
