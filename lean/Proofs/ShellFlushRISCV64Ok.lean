import Proofs.ShellFlushRISCV64Memory
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doOk (b : Boundary p s base state stop) (live : Live p s base t 70)
    (in2 : t.regs.get? .x2 = some (state.frame))
    : ∃ u, Prefix p base stop state t ([event base 70]) u ∧
      Live p s base u 71 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x10 = some (0#64) ∧
      u.mem = t.mem := by
  let m70 := t
  have l70 : Live p s base m70 70 := live
  have h70 := op70 b l70
  let m71 := writeAdvanced base 70 m70 .x10 (0#64)
  have l71 : Live p s base m71 71 := l70.written .x10 _ rfl rfl
  change Prefix p base stop state m70 [event base 70] m71 at h70
  have r71_2 : m71.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m71,m70,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2]
  have r71_10 : m71.regs.get? .x10 = some (0#64) := by
    simp (disch := decide) only [m71,m70,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2]
  exact ⟨m71,h70,l71,r71_2,r71_10,rfl⟩

end Libp2p.ShellFlush.RISCV64
