import Proofs.ShellListenRISCV64Memory
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doAddress (b : Boundary p s base state stop) (live : Live p s base t 76)
    {fd : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.input))
    (in19 : t.regs.get? .x19 = some (state.result))
    (in22 : t.regs.get? .x22 = some (fd))
    : ∃ u, Prefix p base stop state t ([event base 76,event base 77,event base 78]) u ∧
      Live p s base u 79 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.input) ∧
      u.regs.get? .x19 = some (state.result) ∧
      u.regs.get? .x22 = some (fd) ∧
      u.regs.get? .x10 = some ((state.frame + 64#64)) ∧
      u.regs.get? .x11 = some ((state.frame + 192#64)) ∧
      u.regs.get? .x12 = some ((state.result + 8#64)) ∧
      u.mem = t.mem := by
  let m76 := t
  have l76 : Live p s base m76 76 := live
  have r76_2 : m76.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m76,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have h76 := op76 b l76 r76_2
  let m77 := writeAdvanced base 76 m76 .x10 ((state.frame + 64#64))
  have l77 : Live p s base m77 77 := l76.written .x10 _ rfl rfl
  change Prefix p base stop state m76 [event base 76] m77 at h76
  have r77_2 : m77.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m77,m76,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have h77 := op77 b l77 r77_2
  let m78 := writeAdvanced base 77 m77 .x11 ((state.frame + 192#64))
  have l78 : Live p s base m78 78 := l77.written .x11 _ rfl rfl
  change Prefix p base stop state m77 [event base 77] m78 at h77
  have r78_19 : m78.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m78,m77,m76,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have h78 := op78 b l78 r78_19
  let m79 := writeAdvanced base 78 m78 .x12 ((state.result + 8#64))
  have l79 : Live p s base m79 79 := l78.written .x12 _ rfl rfl
  change Prefix p base stop state m78 [event base 78] m79 at h78
  have r79_2 : m79.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m79,m78,m77,m76,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r79_9 : m79.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m79,m78,m77,m76,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r79_18 : m79.regs.get? .x18 = some (state.input) := by
    simp (disch := decide) only [m79,m78,m77,m76,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r79_19 : m79.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m79,m78,m77,m76,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r79_22 : m79.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m79,m78,m77,m76,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r79_10 : m79.regs.get? .x10 = some ((state.frame + 64#64)) := by
    simp (disch := decide) only [m79,m78,m77,m76,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r79_11 : m79.regs.get? .x11 = some ((state.frame + 192#64)) := by
    simp (disch := decide) only [m79,m78,m77,m76,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r79_12 : m79.regs.get? .x12 = some ((state.result + 8#64)) := by
    simp (disch := decide) only [m79,m78,m77,m76,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  exact ⟨m79,h76.append (h77.append (h78)),l79,r79_2,r79_9,r79_18,r79_19,r79_22,r79_10,r79_11,r79_12,rfl⟩

end Libp2p.ShellListen.RISCV64
