import Proofs.MplexEmitRISCV64Verified
import Requirements.MplexEmitRISCV64Equal
import Proofs.MplexEmitRISCV64Costs
import Proofs.MplexEmitRISCV64Safe
import Proofs.MplexEmitRISCV64Length
import Proofs.MplexEmitRISCV64Timing
import Proofs.MplexEmitRISCV64Deterministic
namespace Libp2p.MplexEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false


theorem publicTrace : PublicTraceClaim := by
  refine ⟨(MplexHeader.RISCV64.placement_equal placement).publicTrace,
      ChunkTake.RISCV64.equal.publicTrace,?_⟩
  intro c p p' s t e f
  obtain ⟨x,left,_⟩ := verified e
  obtain ⟨y,right,_⟩ := verified f
  refine ⟨x,y,left,right,?_⟩
  intro k _ j _ l m u v h g
  exact ⟨h.2.2.1,g.2.2.1,h.2.2.2,g.2.2.2,childTrace h g⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s entry
    obtain ⟨t,run,⟨_,_,foot⟩,_⟩ := verified entry
    refine ⟨t,run,foot,?_,(MplexHeader.RISCV64.placement_equal placement),
      ChunkTake.RISCV64.equal⟩
    intro k hk
    have plan := schedule c.q c.initial (entry.valid _ _ .start).transport (entry.valid _ _ .start).capacity
    have h := onPlan plan.1 .start entry.valid k hk
    exact covered _ _ _ _ _ _ _ _ h.1 h.2
  have eff : EffectsClaim := by
    intro c p s entry
    obtain ⟨t,run,⟨_,abi,foot⟩,_⟩ := verified entry
    exact ⟨t,run,abi,foot⟩
  have ref : ReferenceClaim := by
    intro c p s entry
    obtain ⟨t,run,⟨status,_,foot⟩,model⟩ := verified entry
    exact ⟨t,run,status,model,foot⟩
  refine ⟨ref,?_,mem,?_,⟨mem,eff⟩,publicTrace,⟨ref,eff⟩,
    ⟨safeInstructions,(MplexHeader.RISCV64.placement_equal placement).timing,
      ChunkTake.RISCV64.equal.timing,publicTrace⟩,eff⟩
  · intro c p s entry
    obtain ⟨t,run,⟨_,abi,_⟩,_⟩ := verified entry
    exact ⟨t,run,abi⟩
  · intro c p s entry
    obtain ⟨t,run,_⟩ := verified entry
    have plan := schedule c.q c.initial (entry.valid _ _ .start).transport (entry.valid _ _ .start).capacity
    refine ⟨t,run,plan.2,?_,fun _ other => pathUnique other run⟩
    intro k _
    exact ⟨traceLength _ _ _ _ _ _ _ k,fun _ _ _ _ h => childCost h⟩

end Libp2p.MplexEmit.RISCV64
