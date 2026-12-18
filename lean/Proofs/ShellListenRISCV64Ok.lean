import Proofs.ShellListenRISCV64Memory
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doOk (b : Boundary p s base state stop) (live : Live p s base t 95)
    (in2 : t.regs.get? .x2 = some (state.frame))
    : ∃ u, Prefix p base stop state t ([event base 95]) u ∧
      Live p s base u 96 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x10 = some (0#64) ∧
      u.mem = t.mem := by
  let m95 := t
  have l95 : Live p s base m95 95 := live
  have h95 := op95 b l95
  let m96 := writeAdvanced base 95 m95 .x10 (0#64)
  have l96 : Live p s base m96 96 := l95.written .x10 _ rfl rfl
  change Prefix p base stop state m95 [event base 95] m96 at h95
  have r96_2 : m96.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m96,m95,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2]
  have r96_10 : m96.regs.get? .x10 = some (0#64) := by
    simp (disch := decide) only [m96,m95,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2]
  exact ⟨m96,h95,l96,r96_2,r96_10,rfl⟩

end Libp2p.ShellListen.RISCV64
