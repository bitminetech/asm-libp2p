import Requirements.ShellFlushRISCV64Equal
import Proofs.ShellFlushRISCV64Dispatch
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

theorem equal : Discv5.Baseline.Equal requirements := by
  have build (extra : Placement → Machine → Args → Service → Prop)
      (proof : ∀ p s base q stop send, Boundary p s base q stop → Linked p s base q →
        Permitted 11 q.used send → extra p s q send) : Outcomes extra :=
    fun p s base q stop send b link legal =>
      ⟨run b link send legal,proof p s base q stop send b link legal⟩
  have ref : ReferenceClaim :=
    build _ (fun _ _ _ _ _ _ b _ legal => (accounting b.valid legal).1)
  have calls : Callees := ⟨ShellMove.RISCV64.equal,ShellConnEvent.RISCV64.equal,ShellDrop.RISCV64.equal⟩
  have abi : ABIClaim := build _ (fun _ _ _ _ _ _ b _ _ => stack16 b)
  have mem : MemoryClaim :=
    build _ (fun _ _ _ _ _ _ b _ legal => (accounting b.valid legal).2.2.2.2)
  have term : TerminationClaim := by
    apply build
    intro p s base q stop send b _ legal
    have ok := accounting b.valid legal
    exact ⟨ok.2.2.1,ok.2.1,b.limit⟩
  have eff : EffectsClaim := by
    apply build
    intro p s base q stop send b _ legal
    exact rollback _ _ _ _ _ _ _ _ _
  have pub : PublicTraceClaim := by
    apply build
    intro p s base q stop send b _ legal other used request
    simp only [plan,reference,used,request,eq_self,and_self]
  exact ⟨⟨ref,calls⟩,abi,mem,term,⟨mem,eff⟩,pub,⟨ref,mem⟩,⟨by decide +kernel,pub⟩,eff⟩

end Libp2p.ShellFlush.RISCV64
