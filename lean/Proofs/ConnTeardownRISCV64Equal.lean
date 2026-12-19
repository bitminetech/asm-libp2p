import Proofs.ConnTeardownRISCV64Bounds
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem equal : Discv5.Baseline.Equal requirements := by
  have value : ReferenceClaim := by
    intro c p s e
    obtain ⟨tr,u,run,good⟩ := verified e
    exact ⟨tr,u,run,good.1⟩
  have abi : ABIClaim := by
    intro c p s e
    obtain ⟨tr,u,run,good⟩ := verified e
    exact ⟨tr,u,run,good.2.1⟩
  have memory : MemoryClaim := by
    refine ⟨StreamKill.RISCV64.equal, PeerOther.RISCV64.equal, GossipPeerUp.RISCV64.equal, PeerDown.RISCV64.equal, ActionReserve.RISCV64.equal, HeapFree.RISCV64.equal,?_⟩
    intro c p s e
    obtain ⟨tr,u,run,good⟩ := verified e
    exact ⟨tr,u,run,good.2.2⟩
  have term : TerminationClaim := by
    refine ⟨StreamKill.RISCV64.equal.termination, PeerOther.RISCV64.equal.termination, GossipPeerUp.RISCV64.equal.termination, PeerDown.RISCV64.equal.termination, ActionReserve.RISCV64.equal.termination, HeapFree.RISCV64.equal.termination,?_⟩
    intro c p s e
    obtain ⟨tr,u,run,_⟩ := verified e
    exact ⟨tr,u,run,bounded e.1.geometry run,fun _ _ other => other.unique run⟩
  have disclosure : DisclosureClaim := by
    refine ⟨?_,publicTrace⟩
    intro c p s e
    obtain ⟨tr,u,run,good⟩ := verified e
    exact ⟨tr,u,run,good.1,good.2.2⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨tr,u,run,good⟩ := verified e
    exact ⟨tr,u,run,good⟩
  exact ⟨value,abi,memory,term,⟨memory,effects⟩,publicTrace,disclosure,
    ⟨localTiming,
      StreamKill.RISCV64.equal.timing,
      PeerOther.RISCV64.equal.timing,
      GossipPeerUp.RISCV64.equal.timing,
      PeerDown.RISCV64.equal.timing,
      ActionReserve.RISCV64.equal.timing,
      HeapFree.RISCV64.equal.timing,publicTrace⟩,effects⟩

#print axioms equal

end Libp2p.ConnTeardown.RISCV64
