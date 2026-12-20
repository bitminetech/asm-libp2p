import Proofs.RpcMsgARM64Bounds

namespace Libp2p.RpcMsg.ARM64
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
    obtain ⟨es,tr,u,run,good⟩ := verified e
    exact ⟨es,tr,u,run,good.1⟩
  have abi : ABIClaim := by
    intro c s e
    obtain ⟨es,tr,u,run,good⟩ := verified e
    exact ⟨es,tr,u,run,good.2.1⟩
  have memory : MemoryClaim := by
    refine ⟨PbNext.ARM64.equal, Hash.ARM64.equal, TopicFind.ARM64.equal, HeapAlloc.ARM64.equal, ScoreInvalid.ARM64.equal, ?_⟩
    intro c s e
    obtain ⟨es,tr,u,run,good⟩ := verified e
    exact ⟨es,tr,u,run,good.2.2⟩
  have term : TerminationClaim := by
    refine ⟨PbNext.ARM64.equal.termination, Hash.ARM64.equal.termination, TopicFind.ARM64.equal.termination, HeapAlloc.ARM64.equal.termination, ScoreInvalid.ARM64.equal.termination, ?_⟩
    intro c s e
    obtain ⟨es,tr,u,run,_⟩ := verified e
    exact ⟨es,tr,u,run,bounded run,fun _ _ _ other => other.unique run⟩
  have disclosure : DisclosureClaim := by
    refine ⟨?_,publicTrace⟩
    intro c s e
    obtain ⟨es,tr,u,run,good⟩ := verified e
    exact ⟨es,tr,u,run,good.1,good.2.2⟩
  have effects : EffectsClaim := by
    intro c s e
    obtain ⟨es,tr,u,run,good⟩ := verified e
    exact ⟨es,tr,u,run,good⟩
  exact ⟨value,abi,memory,term,⟨memory,effects⟩,publicTrace,disclosure,
    ⟨localTiming,
      PbNext.ARM64.equal.timing, Hash.ARM64.equal.timing, TopicFind.ARM64.equal.timing, HeapAlloc.ARM64.equal.timing, ScoreInvalid.ARM64.equal.timing,
      publicTrace⟩,effects⟩

#print axioms equal

end Libp2p.RpcMsg.ARM64
