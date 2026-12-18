import Proofs.ShellBindRISCV64Memory
namespace Libp2p.ShellBind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doOk (b : Boundary p s base state stop) (live : Live p s base t 101)
    (in2 : t.regs.get? .x2 = some (state.frame))
    : ∃ u, Prefix p base stop state t ([event base 101]) u ∧
      Live p s base u 102 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x10 = some (0#64) ∧
      u.mem = t.mem := by
  let m101 := t
  have l101 : Live p s base m101 101 := live
  have h101 := op101 b l101
  let m102 := writeAdvanced base 101 m101 .x10 (0#64)
  have l102 : Live p s base m102 102 := l101.written .x10 _ rfl rfl
  change Prefix p base stop state m101 [event base 101] m102 at h101
  have r102_2 : m102.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m102,m101,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2]
  have r102_10 : m102.regs.get? .x10 = some (0#64) := by
    simp (disch := decide) only [m102,m101,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2]
  exact ⟨m102,h101,l102,r102_2,r102_10,rfl⟩

end Libp2p.ShellBind.RISCV64
