import Proofs.CtlPruneARM64Complete

namespace Libp2p.CtlPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem equal : Discv5.Baseline.Equal requirements := by
  have value : ReferenceClaim := by
    intro c s e
    obtain ⟨es,ys,u,run,ref,_⟩ := verified e
    exact ⟨es,ys,u,run,ref⟩
  have abi : ABIClaim := by
    intro c s e
    obtain ⟨es,ys,u,run,_,save,_⟩ := verified e
    exact ⟨es,ys,u,run,save⟩
  have memory : MemoryClaim := by
    refine ⟨PbNext.ARM64.equal,MeshRemove.ARM64.equal,?_⟩
    intro c s e
    obtain ⟨es,ys,u,run,_,_,frame⟩ := verified e
    exact ⟨es,ys,u,run,frame⟩
  have term : TerminationClaim := by
    intro c s e
    obtain ⟨es,ys,u,run,_⟩ := verified e
    exact ⟨es,ys,u,run,bounded run,fun _ _ _ other => other.unique run⟩
  have disclosure : DisclosureClaim := by
    refine ⟨?_,publicTrace⟩
    intro c s e
    obtain ⟨es,ys,u,run,ref,_,frame⟩ := verified e
    exact ⟨es,ys,u,run,ref,frame⟩
  have effects : EffectsClaim := by
    intro c s e
    exact verified e
  exact ⟨value,abi,memory,term,⟨memory,effects⟩,publicTrace,disclosure,
    ⟨localTiming,PbNext.ARM64.equal.timing,MeshRemove.ARM64.equal.timing,publicTrace⟩,effects⟩

#print axioms equal

end Libp2p.CtlPrune.ARM64
