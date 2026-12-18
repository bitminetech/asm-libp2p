import Proofs.ShellBindRISCV64Memory
namespace Libp2p.ShellBind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doCloseSocket (b : Boundary p s base state stop) (live : Live p s base t 96)
    {fd res : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in19 : t.regs.get? .x19 = some (state.result))
    (in22 : t.regs.get? .x22 = some (fd))
    (in10 : t.regs.get? .x10 = some (res))
    : ∃ u, Prefix p base stop state t ([event base 96,event base 97,event base 98]) u ∧
      Live p s base u 99 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x19 = some (state.result) ∧
      u.regs.get? .x21 = some ((0#64 - res)) ∧
      u.regs.get? .x10 = some (fd) ∧
      u.regs.get? .x17 = some (57#64) ∧
      u.mem = t.mem := by
  let m96 := t
  have l96 : Live p s base m96 96 := live
  have r96_10 : m96.regs.get? .x10 = some (res) := by
    simp (disch := decide) only [m96,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in19,in22,in10]
  have h96 := op96 b l96 r96_10
  let m97 := writeAdvanced base 96 m96 .x21 ((0#64 - res))
  have l97 : Live p s base m97 97 := l96.written .x21 _ rfl rfl
  change Prefix p base stop state m96 [event base 96] m97 at h96
  have r97_22 : m97.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m97,m96,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in19,in22,in10]
  have h97 := op97 b l97 r97_22
  rw [BitVec.add_zero] at h97
  let m98 := writeAdvanced base 97 m97 .x10 (fd)
  have l98 : Live p s base m98 98 := l97.written .x10 _ rfl rfl
  change Prefix p base stop state m97 [event base 97] m98 at h97
  have h98 := op98 b l98
  let m99 := writeAdvanced base 98 m98 .x17 (57#64)
  have l99 : Live p s base m99 99 := l98.written .x17 _ rfl rfl
  change Prefix p base stop state m98 [event base 98] m99 at h98
  have r99_2 : m99.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m99,m98,m97,m96,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in19,in22,in10]
  have r99_19 : m99.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m99,m98,m97,m96,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in19,in22,in10]
  have r99_21 : m99.regs.get? .x21 = some ((0#64 - res)) := by
    simp (disch := decide) only [m99,m98,m97,m96,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in19,in22,in10]
  have r99_10 : m99.regs.get? .x10 = some (fd) := by
    simp (disch := decide) only [m99,m98,m97,m96,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in19,in22,in10]
  have r99_17 : m99.regs.get? .x17 = some (57#64) := by
    simp (disch := decide) only [m99,m98,m97,m96,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in19,in22,in10]
  exact ⟨m99,h96.append (h97.append (h98)),l99,r99_2,r99_19,r99_21,r99_10,r99_17,rfl⟩

end Libp2p.ShellBind.RISCV64
