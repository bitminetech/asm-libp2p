import Proofs.FanoutMaintainRISCV64Public
noncomputable section

namespace Libp2p.FanoutMaintain.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem equal : Discv5.Baseline.Equal requirements := by
  have value : ReferenceClaim := by
    intro p c s e
    obtain ⟨d,u,run,ref,_⟩ := verified e
    exact ⟨d,u,run,ref⟩
  have abi : ABIClaim := by
    intro p c s e
    obtain ⟨d,u,run,_,save,_⟩ := verified e
    exact ⟨d,u,run,save⟩
  have memory : MemoryClaim := by
    refine ⟨Candidates.RISCV64.equal,Shuffle.RISCV64.equal,?_⟩
    intro p c s e
    obtain ⟨d,u,run,_,_,frame,nested⟩ := verified e
    exact ⟨d,u,run,frame,nested⟩
  have term : TerminationClaim := by
    refine ⟨Shuffle.RISCV64.equal.termination,?_⟩
    intro p c s e
    obtain ⟨d,u,run,_⟩ := verified e
    exact ⟨d,u,run,bounded run,fun _ _ other => other.unique run⟩
  have disclosure : DisclosureClaim := by
    refine ⟨?_,publicTrace⟩
    intro p c s e
    obtain ⟨d,u,run,ref,_,frame,_⟩ := verified e
    exact ⟨d,u,run,ref,frame⟩
  have effects : EffectsClaim := by
    intro p c s e
    exact verified e
  exact ⟨value,abi,memory,term,⟨memory,effects⟩,publicTrace,disclosure,
    ⟨localTiming,Candidates.RISCV64.equal.timing,Shuffle.RISCV64.equal.timing,publicTrace⟩,effects⟩

#print axioms equal

end Libp2p.FanoutMaintain.RISCV64
