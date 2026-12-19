import Proofs.FanoutMaintainX86_64Public

namespace Libp2p.FanoutMaintain.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem equal : Discv5.Baseline.Equal requirements := by
  have value : ReferenceClaim := by
    intro rights c s e
    obtain ⟨d,u,run,ref,_⟩ := verified e
    exact ⟨d,u,run,ref⟩
  have abi : ABIClaim := by
    intro rights c s e
    obtain ⟨d,u,run,_,save,_⟩ := verified e
    exact ⟨d,u,run,save⟩
  have memory : MemoryClaim := by
    refine ⟨Candidates.X86_64.equal,Shuffle.X86_64.equal,?_⟩
    intro rights c s e
    obtain ⟨d,u,run,_,_,frame,nested⟩ := verified e
    exact ⟨d,u,run,frame,nested⟩
  have term : TerminationClaim := by
    refine ⟨Shuffle.X86_64.equal.termination,?_⟩
    intro rights c s e
    obtain ⟨d,u,run,_⟩ := verified e
    exact ⟨d,u,run,bounded run,fun _ _ other => other.unique run⟩
  have disclosure : DisclosureClaim := by
    refine ⟨?_,publicTrace⟩
    intro rights c s e
    obtain ⟨d,u,run,ref,_,frame,_⟩ := verified e
    exact ⟨d,u,run,ref,frame⟩
  have effects : EffectsClaim := by
    intro rights c s e
    exact verified e
  exact ⟨value,abi,memory,term,⟨memory,effects⟩,publicTrace,disclosure,
    ⟨localTiming,Candidates.X86_64.equal.timing,Shuffle.X86_64.equal.timing,publicTrace⟩,effects⟩

#print axioms equal

end Libp2p.FanoutMaintain.X86_64
