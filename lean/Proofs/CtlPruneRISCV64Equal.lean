import Proofs.CtlPruneRISCV64Complete
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem equal : Discv5.Baseline.Equal requirements := by
  have value : ReferenceClaim := by
    intro c p s e
    obtain ⟨es,ys,u,run,ref,_⟩ := verified e
    exact ⟨es,ys,u,run,ref⟩
  have abi : ABIClaim := by
    intro c p s e
    obtain ⟨es,ys,u,run,_,save,_⟩ := verified e
    exact ⟨es,ys,u,run,save⟩
  have memory : MemoryClaim := by
    refine ⟨PbNext.RISCV64.equal,MeshRemove.RISCV64.equal,?_⟩
    intro c p s e
    obtain ⟨es,ys,u,run,_,_,frame⟩ := verified e
    exact ⟨es,ys,u,run,frame⟩
  have term : TerminationClaim := by
    intro c p s e
    obtain ⟨es,ys,u,run,_⟩ := verified e
    exact ⟨es,ys,u,run,bounded run,fun _ _ _ other => other.unique run⟩
  have disclosure : DisclosureClaim := by
    refine ⟨?_,publicTrace⟩
    intro c p s e
    obtain ⟨es,ys,u,run,ref,_,frame⟩ := verified e
    exact ⟨es,ys,u,run,ref,frame⟩
  have effects : EffectsClaim := by
    intro c p s e
    exact verified e
  exact ⟨value,abi,memory,term,⟨memory,effects⟩,publicTrace,disclosure,
    ⟨localTiming,PbNext.RISCV64.equal.timing,MeshRemove.RISCV64.equal.timing,publicTrace⟩,effects⟩

#print axioms equal

end Libp2p.CtlPrune.RISCV64
