import Proofs.RpcMsgX86_64Bounds

namespace Libp2p.RpcMsg.X86_64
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
    obtain ⟨es,tr,u,run,good⟩ := verified e
    exact ⟨es,tr,u,run,good.1⟩
  have abi : ABIClaim := by
    intro rights c s e
    obtain ⟨es,tr,u,run,good⟩ := verified e
    exact ⟨es,tr,u,run,good.2.1⟩
  have memory : MemoryClaim := by
    refine ⟨PbNext.X86_64.equal, Hash.X86_64.equal, TopicFind.X86_64.equal, HeapAlloc.X86_64.equal, ScoreInvalid.X86_64.equal, ?_⟩
    intro rights c s e
    obtain ⟨es,tr,u,run,good⟩ := verified e
    exact ⟨es,tr,u,run,good.2.2⟩
  have term : TerminationClaim := by
    refine ⟨PbNext.X86_64.equal.termination, Hash.X86_64.equal.termination, TopicFind.X86_64.equal.termination, HeapAlloc.X86_64.equal.termination, ScoreInvalid.X86_64.equal.termination, ?_⟩
    intro rights c s e
    obtain ⟨es,tr,u,run,_⟩ := verified e
    exact ⟨es,tr,u,run,bounded run,fun _ _ _ other => other.unique run⟩
  have disclosure : DisclosureClaim := by
    refine ⟨?_,publicTrace⟩
    intro rights c s e
    obtain ⟨es,tr,u,run,good⟩ := verified e
    exact ⟨es,tr,u,run,good.1,good.2.2⟩
  have effects : EffectsClaim := by
    intro rights c s e
    obtain ⟨es,tr,u,run,good⟩ := verified e
    exact ⟨es,tr,u,run,good⟩
  exact ⟨value,abi,memory,term,⟨memory,effects⟩,publicTrace,disclosure,
    ⟨localTiming,
      PbNext.X86_64.equal.timing, Hash.X86_64.equal.timing, TopicFind.X86_64.equal.timing, HeapAlloc.X86_64.equal.timing, ScoreInvalid.X86_64.equal.timing,
      publicTrace⟩,effects⟩

#print axioms equal

end Libp2p.RpcMsg.X86_64
