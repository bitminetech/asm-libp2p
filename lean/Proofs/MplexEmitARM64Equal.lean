import Proofs.MplexEmitARM64Verified
import Requirements.MplexEmitARM64Equal
import Proofs.MplexEmitARM64Costs
import Proofs.MplexEmitARM64Safe
import Proofs.MplexEmitARM64Length
import Proofs.MplexEmitARM64Timing
import Proofs.MplexEmitARM64Deterministic
namespace Libp2p.MplexEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false


theorem publicTrace : PublicTraceClaim := by
  intro b s t q initial e f bp sp ip op rp
  obtain ⟨x,left,_⟩ := verified e
  obtain ⟨y,right,_⟩ := verified f
  refine ⟨x,y,left,right,?_⟩
  intro k _
  refine ⟨by rw [bp,sp,ip,op,rp],?_⟩
  intro j _ l m u v h g
  have same : instanceAt b s q k j = instanceAt b t q k j := by
    simp only [instanceAt,buffers,bp,sp,ip,op,rp]
  rw [← same] at g
  exact childTrace h g

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q initial entry
    obtain ⟨t,run,⟨_,_,foot⟩,_⟩ := verified entry
    refine ⟨t,run,foot,?_,(MplexHeader.ARM64.placement_equal placement),
      ChunkTake.ARM64.equal⟩
    intro k hk
    have plan := schedule q initial (entry.valid _ _ .start).transport (entry.valid _ _ .start).capacity
    have h := onPlan plan.1 .start entry.valid k hk
    exact covered _ _ _ _ _ _ _ _ h.1 h.2
  have eff : EffectsClaim := by
    intro b s q initial entry
    obtain ⟨t,run,⟨_,abi,foot⟩,_⟩ := verified entry
    exact ⟨t,run,abi,foot⟩
  have ref : ReferenceClaim := by
    intro b s q initial entry
    obtain ⟨t,run,⟨status,_,foot⟩,model⟩ := verified entry
    exact ⟨t,run,status,model,foot⟩
  refine ⟨ref,?_,mem,?_,⟨mem,eff⟩,publicTrace,⟨ref,eff⟩,
    ⟨safeInstructions,(MplexHeader.ARM64.placement_equal placement).timing,
      ChunkTake.ARM64.equal.timing,publicTrace⟩,eff⟩
  · intro b s q initial entry
    obtain ⟨t,run,⟨_,abi,_⟩,_⟩ := verified entry
    exact ⟨t,run,abi⟩
  · intro b s q initial entry
    obtain ⟨t,run,_⟩ := verified entry
    have plan := schedule q initial (entry.valid _ _ .start).transport (entry.valid _ _ .start).capacity
    refine ⟨t,run,plan.2,?_,fun _ other => pathUnique other run⟩
    intro k _
    exact ⟨traceLength _ _ _ _ _ _ _ k,fun _ _ _ _ h => childCost h⟩

end Libp2p.MplexEmit.ARM64
