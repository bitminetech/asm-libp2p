import Proofs.ShellBindRISCV64Memory
namespace Libp2p.ShellBind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doOpenFailed (b : Boundary p s base state stop) (live : Live p s base t 94)
    {res : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in19 : t.regs.get? .x19 = some (state.result))
    (in10 : t.regs.get? .x10 = some (res))
    : ∃ u, Prefix p base stop state t ([event base 94,event base 95]) u ∧
      Live p s base u 100 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x19 = some (state.result) ∧
      u.regs.get? .x21 = some ((0#64 - res)) ∧
      u.mem = t.mem := by
  let m94 := t
  have l94 : Live p s base m94 94 := live
  have r94_10 : m94.regs.get? .x10 = some (res) := by
    simp (disch := decide) only [m94,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in19,in10]
  have h94 := op94 b l94 r94_10
  let m95 := writeAdvanced base 94 m94 .x21 ((0#64 - res))
  have l95 : Live p s base m95 95 := l94.written .x21 _ rfl rfl
  change Prefix p base stop state m94 [event base 94] m95 at h94
  have h95 := branch95 b l95
  let m96 := jumpAdvanced base 95 m95 (sitePC base 100)
  have l96 : Live p s base m96 100 := l95.jumped
  have r96_2 : m96.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m96,m95,m94,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in19,in10]
  have r96_19 : m96.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m96,m95,m94,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in19,in10]
  have r96_21 : m96.regs.get? .x21 = some ((0#64 - res)) := by
    simp (disch := decide) only [m96,m95,m94,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in19,in10]
  exact ⟨m96,h94.append (h95),l96,r96_2,r96_19,r96_21,rfl⟩

end Libp2p.ShellBind.RISCV64
