import Proofs.OnUnsubscribeX86_64Bounds

namespace Libp2p.OnUnsubscribe.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {i j : Nat}

theorem equal : Discv5.Baseline.Equal requirements := by
  have value : ReferenceClaim := by
    intro rights c s e
    obtain ⟨tr,u,run,good,_⟩ := verified e
    exact ⟨tr,u,run,good.1⟩
  have abi : ABIClaim := by
    intro rights c s e
    obtain ⟨tr,u,run,good,_⟩ := verified e
    exact ⟨tr,u,run,good.2.1⟩
  have memory : MemoryClaim := by
    refine ⟨PruneTo.X86_64.equal,GSAnnounce.X86_64.equal,MeshRemove.X86_64.equal,?_⟩
    intro rights c s e
    obtain ⟨tr,u,run,good,_⟩ := verified e
    exact ⟨tr,u,run,good.2.2⟩
  have term : TerminationClaim := by
    intro rights c s e
    obtain ⟨tr,u,run,_⟩ := verified e
    exact ⟨tr,u,run,bounded e.1.geometry run,fun _ _ other => other.unique run⟩
  have disclosure : DisclosureClaim := by
    refine ⟨?_,publicTrace⟩
    intro rights c s e
    obtain ⟨tr,u,run,good,_⟩ := verified e
    exact ⟨tr,u,run,good.1,good.2.2⟩
  have effects : EffectsClaim := by
    intro rights c s e
    obtain ⟨tr,u,run,good,_⟩ := verified e
    exact ⟨tr,u,run,good⟩
  exact ⟨value,abi,memory,term,⟨memory,effects⟩,publicTrace,disclosure,
    ⟨localTiming,PruneTo.X86_64.equal.timing,GSAnnounce.X86_64.equal.timing,
      MeshRemove.X86_64.equal.timing,publicTrace⟩,effects⟩

#print axioms equal

end Libp2p.OnUnsubscribe.X86_64
