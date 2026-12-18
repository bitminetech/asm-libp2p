import Proofs.ShellAcceptPendingRISCV64Memory
namespace Libp2p.ShellAcceptPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doFull (b : Boundary p s base state stop) (live : Live p s base t 28)
    (in2 : t.regs.get? .x2 = some (state.frame))
    : ∃ u, Prefix p base stop state t ([event base 28]) u ∧
      Live p s base u 64 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.mem = t.mem := by
  let m28 := t
  have l28 : Live p s base m28 28 := live
  have h28 := branch28 b l28
  let m29 := jumpAdvanced base 28 m28 (sitePC base 64)
  have l29 : Live p s base m29 64 := l28.jumped
  have r29_2 : m29.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m29,m28,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2]
  exact ⟨m29,h28,l29,r29_2,rfl⟩

end Libp2p.ShellAcceptPending.RISCV64
