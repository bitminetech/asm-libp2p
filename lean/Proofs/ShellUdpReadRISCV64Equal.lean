import Requirements.ShellUdpReadRISCV64Equal
import Proofs.ShellUdpReadRISCV64Walk
namespace Libp2p.ShellUdpRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

theorem equal : Discv5.Baseline.Equal requirements := by
  have build (extra : Placement → Machine → Args → Service → Prop)
      (proof : ∀ p s base q stop read, Boundary p s base q stop → Linked p s base q →
        Permitted read → extra p s q read) : Outcomes extra :=
    fun p s base q stop read e linked legal =>
      ⟨run e linked legal,proof p s base q stop read e linked legal⟩
  have ref : ReferenceClaim :=
    build _ (fun _ _ _ _ _ _ e _ legal => (accounting .linux e.valid legal).1)
  have calls : Callees := ShellAddress.RISCV64.Linux.equal
  have abi : ABIClaim := build _ (fun _ _ _ _ _ _ e _ _ => stackAligned e)
  have mem : MemoryClaim := build _ (fun _ _ _ _ _ _ e _ legal => (accounting .linux e.valid legal).2)
  have term : TerminationClaim := by
    apply build
    intro p s base q stop read e _ legal
    exact (accounting .linux e.valid legal).2.2.2.2.2.2.2
  have eff : EffectsClaim := by
    apply build
    intro p s base q stop read _ _ _ short
    unfold reference
    cases q.request.room / 64 <;> simp [collect,short]
  have pub : PublicTraceClaim :=
    build _ (fun _ _ _ _ _ _ _ _ _ _ pub => sameSchedule .linux _ pub)
  exact ⟨⟨ref,calls⟩,abi,mem,term,⟨mem,eff⟩,pub,⟨ref,mem⟩,⟨by decide +kernel,pub⟩,eff⟩

end Libp2p.ShellUdpRead.RISCV64
