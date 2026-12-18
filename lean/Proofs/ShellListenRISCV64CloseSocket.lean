import Proofs.ShellListenRISCV64Memory
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doCloseSocket (b : Boundary p s base state stop) (live : Live p s base t 90)
    {fd res : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in19 : t.regs.get? .x19 = some (state.result))
    (in22 : t.regs.get? .x22 = some (fd))
    (in10 : t.regs.get? .x10 = some (res))
    : ∃ u, Prefix p base stop state t ([event base 90,event base 91,event base 92]) u ∧
      Live p s base u 93 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x19 = some (state.result) ∧
      u.regs.get? .x21 = some ((0#64 - res)) ∧
      u.regs.get? .x10 = some (fd) ∧
      u.regs.get? .x17 = some (57#64) ∧
      u.mem = t.mem := by
  let m90 := t
  have l90 : Live p s base m90 90 := live
  have r90_10 : m90.regs.get? .x10 = some (res) := by
    simp (disch := decide) only [m90,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in19,in22,in10]
  have h90 := op90 b l90 r90_10
  let m91 := writeAdvanced base 90 m90 .x21 ((0#64 - res))
  have l91 : Live p s base m91 91 := l90.written .x21 _ rfl rfl
  change Prefix p base stop state m90 [event base 90] m91 at h90
  have r91_22 : m91.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m91,m90,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in19,in22,in10]
  have h91 := op91 b l91 r91_22
  rw [BitVec.add_zero] at h91
  let m92 := writeAdvanced base 91 m91 .x10 (fd)
  have l92 : Live p s base m92 92 := l91.written .x10 _ rfl rfl
  change Prefix p base stop state m91 [event base 91] m92 at h91
  have h92 := op92 b l92
  let m93 := writeAdvanced base 92 m92 .x17 (57#64)
  have l93 : Live p s base m93 93 := l92.written .x17 _ rfl rfl
  change Prefix p base stop state m92 [event base 92] m93 at h92
  have r93_2 : m93.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m93,m92,m91,m90,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in19,in22,in10]
  have r93_19 : m93.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m93,m92,m91,m90,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in19,in22,in10]
  have r93_21 : m93.regs.get? .x21 = some ((0#64 - res)) := by
    simp (disch := decide) only [m93,m92,m91,m90,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in19,in22,in10]
  have r93_10 : m93.regs.get? .x10 = some (fd) := by
    simp (disch := decide) only [m93,m92,m91,m90,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in19,in22,in10]
  have r93_17 : m93.regs.get? .x17 = some (57#64) := by
    simp (disch := decide) only [m93,m92,m91,m90,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in19,in22,in10]
  exact ⟨m93,h90.append (h91.append (h92)),l93,r93_2,r93_19,r93_21,r93_10,r93_17,rfl⟩

end Libp2p.ShellListen.RISCV64
