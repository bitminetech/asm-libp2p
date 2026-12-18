import Proofs.ShellAcceptPendingRISCV64Memory
namespace Libp2p.ShellAcceptPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doOk (b : Boundary p s base state stop) (live : Live p s base t 64)
    (in2 : t.regs.get? .x2 = some (state.frame))
    : ∃ u, Prefix p base stop state t ([event base 64]) u ∧
      Live p s base u 65 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x10 = some (0#64) ∧
      u.mem = t.mem := by
  let m64 := t
  have l64 : Live p s base m64 64 := live
  have h64 := op64 b l64
  let m65 := writeAdvanced base 64 m64 .x10 (0#64)
  have l65 : Live p s base m65 65 := l64.written .x10 _ rfl rfl
  change Prefix p base stop state m64 [event base 64] m65 at h64
  have r65_2 : m65.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m65,m64,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2]
  have r65_10 : m65.regs.get? .x10 = some (0#64) := by
    simp (disch := decide) only [m65,m64,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2]
  exact ⟨m65,h64,l65,r65_2,r65_10,rfl⟩

end Libp2p.ShellAcceptPending.RISCV64
