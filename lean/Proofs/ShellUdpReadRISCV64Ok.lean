import Proofs.ShellUdpReadRISCV64Memory
namespace Libp2p.ShellUdpRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doOk (b : Boundary p s base state stop) (live : Live p s base t 56)
    (in2 : t.regs.get? .x2 = some (state.frame))
    : ∃ u, Prefix p base stop state t ([event base 56]) u ∧
      Live p s base u 57 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x10 = some (0#64) ∧
      u.mem = t.mem := by
  let m56 := t
  have l56 : Live p s base m56 56 := live
  have h56 := op56 b l56
  let m57 := writeAdvanced base 56 m56 .x10 (0#64)
  have l57 : Live p s base m57 57 := l56.written .x10 _ rfl rfl
  change Prefix p base stop state m56 [event base 56] m57 at h56
  have r57_2 : m57.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m57,m56,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2]
  have r57_10 : m57.regs.get? .x10 = some (0#64) := by
    simp (disch := decide) only [m57,m56,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2]
  exact ⟨m57,h56,l57,r57_2,r57_10,rfl⟩

end Libp2p.ShellUdpRead.RISCV64
