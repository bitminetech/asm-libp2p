import Proofs.ShellListenRISCV64Memory
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doOpenFailed (b : Boundary p s base state stop) (live : Live p s base t 88)
    {res : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in19 : t.regs.get? .x19 = some (state.result))
    (in10 : t.regs.get? .x10 = some (res))
    : ∃ u, Prefix p base stop state t ([event base 88,event base 89]) u ∧
      Live p s base u 94 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x19 = some (state.result) ∧
      u.regs.get? .x21 = some ((0#64 - res)) ∧
      u.mem = t.mem := by
  let m88 := t
  have l88 : Live p s base m88 88 := live
  have r88_10 : m88.regs.get? .x10 = some (res) := by
    simp (disch := decide) only [m88,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in19,in10]
  have h88 := op88 b l88 r88_10
  let m89 := writeAdvanced base 88 m88 .x21 ((0#64 - res))
  have l89 : Live p s base m89 89 := l88.written .x21 _ rfl rfl
  change Prefix p base stop state m88 [event base 88] m89 at h88
  have h89 := branch89 b l89
  let m90 := jumpAdvanced base 89 m89 (sitePC base 94)
  have l90 : Live p s base m90 94 := l89.jumped
  have r90_2 : m90.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m90,m89,m88,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in19,in10]
  have r90_19 : m90.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m90,m89,m88,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in19,in10]
  have r90_21 : m90.regs.get? .x21 = some ((0#64 - res)) := by
    simp (disch := decide) only [m90,m89,m88,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in19,in10]
  exact ⟨m90,h88.append (h89),l90,r90_2,r90_19,r90_21,rfl⟩

end Libp2p.ShellListen.RISCV64
