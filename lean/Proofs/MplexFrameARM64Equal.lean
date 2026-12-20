import Proofs.MplexFrameARM64Bounds

namespace Libp2p.MplexFrame.ARM64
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
    refine ⟨MuxFind.ARM64.equal, StreamNew.ARM64.equal, MuxRst.ARM64.equal, StreamIndex.ARM64.equal, MuxEndFrame.ARM64.equal, MuxError.ARM64.equal, ?_⟩
    intro c s e
    obtain ⟨tr,u,run,good⟩ := verified e
    exact ⟨tr,u,run,good.2.2⟩
  have term : TerminationClaim := by
    refine ⟨MuxFind.ARM64.equal.termination, StreamNew.ARM64.equal.termination, MuxRst.ARM64.equal.termination, StreamIndex.ARM64.equal.termination, MuxEndFrame.ARM64.equal.termination, MuxError.ARM64.equal.termination, ?_⟩
    intro c s e
    obtain ⟨tr,u,run,_⟩ := verified e
    exact ⟨tr,u,run,bounded run,fun _ _ other => other.unique run⟩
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
      MuxFind.ARM64.equal.timing, StreamNew.ARM64.equal.timing, MuxRst.ARM64.equal.timing, StreamIndex.ARM64.equal.timing, MuxEndFrame.ARM64.equal.timing, MuxError.ARM64.equal.timing,
      publicTrace⟩,effects⟩

#print axioms equal

end Libp2p.MplexFrame.ARM64
