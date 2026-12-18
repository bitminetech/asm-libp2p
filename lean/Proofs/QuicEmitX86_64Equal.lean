import Requirements.QuicEmitX86_64Equal
import Proofs.QuicEmitX86_64Costs
import Proofs.QuicEmitX86_64Safe
import Proofs.QuicEmitX86_64Bound
import Proofs.QuicEmitX86_64Deterministic
namespace Libp2p.QuicEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q initial e f bp sp ip op
  obtain ⟨x,left,_⟩ := verified e
  obtain ⟨y,right,_⟩ := verified f
  refine ⟨x,y,left,right,?_⟩
  intro k _
  refine ⟨by rw [bp,sp,ip,op],?_⟩
  intro j _ l m u v h g
  have same : instanceAt b s q k j = instanceAt b t q k j := by
    simp only [instanceAt,buffers,bp,sp,ip,op]
  rw [← same] at g
  exact childTrace h g

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q initial entry
    obtain ⟨t,run,⟨_,_,foot⟩,_⟩ := verified entry
    refine ⟨t,run,foot,?_,QReset.X86_64.equal,
      QEvent.X86_64.equal,
      StreamHandle.X86_64.equal,
      QRoom.X86_64.equal,
      ChunkTake.X86_64.equal⟩
    intro k hk
    have plan := schedule q initial (entry.valid _ _ .start).valid
    have h := onPlan plan.1 .start entry.valid k hk
    exact covered _ _ _ _ _ _ _ h.1 h.2
  have eff : EffectsClaim := by
    intro r b s q initial entry
    obtain ⟨t,run,⟨_,abi,foot⟩,_⟩ := verified entry
    exact ⟨t,run,abi,foot⟩
  have ref : ReferenceClaim := by
    intro r b s q initial entry
    obtain ⟨t,run,⟨status,_,foot⟩,model⟩ := verified entry
    exact ⟨t,run,status,model,foot⟩
  refine ⟨ref,?_,mem,?_,⟨mem,eff⟩,publicTrace,⟨ref,eff⟩,
    ⟨timing,QReset.X86_64.equal.timing,
      QEvent.X86_64.equal.timing,
      StreamHandle.X86_64.equal.timing,
      QRoom.X86_64.equal.timing,
      ChunkTake.X86_64.equal.timing,publicTrace⟩,eff⟩
  · intro r b s q initial entry
    obtain ⟨t,run,⟨_,abi,_⟩,_⟩ := verified entry
    exact ⟨t,run,abi⟩
  · intro r b s q initial entry
    obtain ⟨t,run,_⟩ := verified entry
    have plan := schedule q initial (entry.valid _ _ .start).valid
    refine ⟨t,run,plan.2,?_,fun _ other => pathUnique other run⟩
    intro k _
    exact ⟨by rw [traceAt,List.length_map]; exact bounded _ k,fun _ _ _ _ h => childCost h⟩

end Libp2p.QuicEmit.X86_64
