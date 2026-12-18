import Requirements.ShellListenRISCV64Equal
import Proofs.ShellListenRISCV64Run
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

theorem equal : Discv5.Baseline.Equal requirements := by
  have build (extra : Args → Prop)
      (proof : ∀ p s base q stop, Boundary p s base q stop → Linked p s base q →
        extra q) : Outcomes extra :=
    fun p s base q stop e linked =>
      ⟨run e linked,proof p s base q stop e linked⟩
  have ref : ReferenceClaim := build _ (fun _ _ _ _ _ e _ d => (accounting .linux e.valid d).2)
  have calls : Callees := ⟨ShellAddress.RISCV64.Linux.equal,ShellSockaddr.RISCV64.Linux.equal⟩
  have abi : ABIClaim := build _ (fun _ _ _ _ _ e _ => stackAligned e)
  have mem : MemoryClaim := build _ (fun _ _ _ _ _ e _ d => (accounting .linux e.valid d).1)
  have term : TerminationClaim := build _ (fun _ _ _ _ _ _ _ => limited _)
  have eff : EffectsClaim := build _ (fun _ _ _ _ _ e _ d => (accounting .linux e.valid d).2)
  have pub : PublicTraceClaim := build _ (fun _ _ _ _ _ _ _ => schedule _)
  exact ⟨⟨ref,calls⟩,abi,mem,term,⟨mem,eff⟩,pub,⟨ref,mem⟩,⟨by decide +kernel,pub⟩,eff⟩

end Libp2p.ShellListen.RISCV64
