import Proofs.ConnTeardownX86_64Bounds

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem equal : Discv5.Baseline.Equal requirements := by
  have value : ReferenceClaim := by
    intro rights c s e
    obtain ⟨tr,u,run,good⟩ := verified e
    exact ⟨tr,u,run,good.1⟩
  have abi : ABIClaim := by
    intro rights c s e
    obtain ⟨tr,u,run,good⟩ := verified e
    exact ⟨tr,u,run,good.2.1⟩
  have memory : MemoryClaim := by
    refine ⟨StreamKill.X86_64.equal, PeerOther.X86_64.equal, GossipPeerUp.X86_64.equal, PeerDown.X86_64.equal, ActionReserve.X86_64.equal, HeapFree.X86_64.equal,?_⟩
    intro rights c s e
    obtain ⟨tr,u,run,good⟩ := verified e
    exact ⟨tr,u,run,good.2.2⟩
  have term : TerminationClaim := by
    refine ⟨StreamKill.X86_64.equal.termination, PeerOther.X86_64.equal.termination, GossipPeerUp.X86_64.equal.termination, PeerDown.X86_64.equal.termination, ActionReserve.X86_64.equal.termination, HeapFree.X86_64.equal.termination,?_⟩
    intro rights c s e
    obtain ⟨tr,u,run,_⟩ := verified e
    exact ⟨tr,u,run,bounded e.1.geometry run,fun _ _ other => other.unique run⟩
  have disclosure : DisclosureClaim := by
    refine ⟨?_,publicTrace⟩
    intro rights c s e
    obtain ⟨tr,u,run,good⟩ := verified e
    exact ⟨tr,u,run,good.1,good.2.2⟩
  have effects : EffectsClaim := by
    intro rights c s e
    obtain ⟨tr,u,run,good⟩ := verified e
    exact ⟨tr,u,run,good⟩
  exact ⟨value,abi,memory,term,⟨memory,effects⟩,publicTrace,disclosure,
    ⟨localTiming,
      StreamKill.X86_64.equal.timing,
      PeerOther.X86_64.equal.timing,
      GossipPeerUp.X86_64.equal.timing,
      PeerDown.X86_64.equal.timing,
      ActionReserve.X86_64.equal.timing,
      HeapFree.X86_64.equal.timing,publicTrace⟩,effects⟩

#print axioms equal

end Libp2p.ConnTeardown.X86_64
