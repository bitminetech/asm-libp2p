import Requirements.QuicEmitRISCV64Equal
import Proofs.QuicEmitRISCV64Costs
import Proofs.QuicEmitRISCV64Safe
import Proofs.QuicEmitRISCV64Bound
import Proofs.QuicEmitRISCV64Deterministic
namespace Libp2p.QuicEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)

attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false


theorem publicTrace : PublicTraceClaim := by
  refine ⟨QReset.RISCV64.equal.publicTrace,
      QEvent.RISCV64.equal.publicTrace,
      StreamHandle.RISCV64.equal.publicTrace,
      QRoom.RISCV64.equal.publicTrace,
      ChunkTake.RISCV64.equal.publicTrace,?_⟩
  intro c p p' s t e f
  obtain ⟨x,left,_⟩ := verified e
  obtain ⟨y,right,_⟩ := verified f
  refine ⟨x,y,left,right,?_⟩
  intro k _ j _ l m u v h g
  exact ⟨h.2.1,g.2.1,h.2.2,g.2.2⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s entry
    obtain ⟨t,run,⟨_,_,foot⟩,_⟩ := verified entry
    refine ⟨t,run,foot,?_,QReset.RISCV64.equal,
      QEvent.RISCV64.equal,
      StreamHandle.RISCV64.equal,
      QRoom.RISCV64.equal,
      ChunkTake.RISCV64.equal⟩
    intro k hk
    have plan := schedule c.q c.initial (entry.valid _ _ .start).valid
    have h := onPlan plan.1 .start entry.valid k hk
    exact covered _ _ _ _ _ _ _ h.1 h.2
  have eff : EffectsClaim := by
    intro c p s entry
    obtain ⟨t,run,⟨_,abi,foot⟩,_⟩ := verified entry
    exact ⟨t,run,abi,foot⟩
  have ref : ReferenceClaim := by
    intro c p s entry
    obtain ⟨t,run,⟨status,_,foot⟩,model⟩ := verified entry
    exact ⟨t,run,status,model,foot⟩
  refine ⟨ref,?_,mem,?_,⟨mem,eff⟩,publicTrace,⟨ref,eff⟩,
    ⟨timing,QReset.RISCV64.equal.timing,
      QEvent.RISCV64.equal.timing,
      StreamHandle.RISCV64.equal.timing,
      QRoom.RISCV64.equal.timing,
      ChunkTake.RISCV64.equal.timing,publicTrace⟩,eff⟩
  · intro c p s entry
    obtain ⟨t,run,⟨_,abi,_⟩,_⟩ := verified entry
    exact ⟨t,run,abi⟩
  · intro c p s entry
    obtain ⟨t,run,_⟩ := verified entry
    have plan := schedule c.q c.initial (entry.valid _ _ .start).valid
    refine ⟨t,run,plan.2,?_,fun _ other => pathUnique other run⟩
    intro k _
    exact ⟨by rw [traceAt,List.length_map]; exact bounded _ k,fun _ _ _ _ h => childCost h⟩

end Libp2p.QuicEmit.RISCV64
