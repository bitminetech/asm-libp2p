import Proofs.OnUnsubscribeRISCV64Bounds
noncomputable section

namespace Libp2p.OnUnsubscribe.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open MplexHeader.RISCV64 (execute_stack_adjust)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
variable {i j : Nat}

theorem equal : Discv5.Baseline.Equal requirements := by
  have value : ReferenceClaim := by
    intro c p s e
    obtain ⟨tr,u,run,good,_⟩ := verified e
    exact ⟨tr,u,run,good.1⟩
  have abi : ABIClaim := by
    intro c p s e
    obtain ⟨tr,u,run,good,_⟩ := verified e
    exact ⟨tr,u,run,good.2.1⟩
  have memory : MemoryClaim := by
    refine ⟨PruneTo.RISCV64.equal,GSAnnounce.RISCV64.equal,MeshRemove.RISCV64.equal,?_⟩
    intro c p s e
    obtain ⟨tr,u,run,good,_⟩ := verified e
    exact ⟨tr,u,run,good.2.2⟩
  have term : TerminationClaim := by
    intro c p s e
    obtain ⟨tr,u,run,_⟩ := verified e
    exact ⟨tr,u,run,bounded e.1.geometry run,fun _ _ other => other.unique run⟩
  have disclosure : DisclosureClaim := by
    refine ⟨?_,publicTrace⟩
    intro c p s e
    obtain ⟨tr,u,run,good,_⟩ := verified e
    exact ⟨tr,u,run,good.1,good.2.2⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨tr,u,run,good,_⟩ := verified e
    exact ⟨tr,u,run,good⟩
  exact ⟨value,abi,memory,term,⟨memory,effects⟩,publicTrace,disclosure,
    ⟨localTiming,PruneTo.RISCV64.equal.timing,GSAnnounce.RISCV64.equal.timing,
      MeshRemove.RISCV64.equal.timing,publicTrace⟩,effects⟩

#print axioms equal

end Libp2p.OnUnsubscribe.RISCV64
