import Proofs.ShellBindRISCV64Memory
namespace Libp2p.ShellBind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doV6Test (b : Boundary p s base state stop) (live : Live p s base t 34)
    {fd dom : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.input))
    (in19 : t.regs.get? .x19 = some (state.result))
    (in22 : t.regs.get? .x22 = some (fd))
    (in20 : t.regs.get? .x20 = some (dom))
    : ∃ u, Prefix p base stop state t ([event base 34]) u ∧
      Live p s base u 35 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.input) ∧
      u.regs.get? .x19 = some (state.result) ∧
      u.regs.get? .x22 = some (fd) ∧
      u.regs.get? .x20 = some (dom) ∧
      u.regs.get? .x5 = some (10#64) ∧
      u.mem = t.mem := by
  let m34 := t
  have l34 : Live p s base m34 34 := live
  have h34 := op34 b l34
  let m35 := writeAdvanced base 34 m34 .x5 (10#64)
  have l35 : Live p s base m35 35 := l34.written .x5 _ rfl rfl
  change Prefix p base stop state m34 [event base 34] m35 at h34
  have r35_2 : m35.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m35,m34,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  have r35_9 : m35.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m35,m34,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  have r35_18 : m35.regs.get? .x18 = some (state.input) := by
    simp (disch := decide) only [m35,m34,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  have r35_19 : m35.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m35,m34,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  have r35_22 : m35.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m35,m34,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  have r35_20 : m35.regs.get? .x20 = some (dom) := by
    simp (disch := decide) only [m35,m34,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  have r35_5 : m35.regs.get? .x5 = some (10#64) := by
    simp (disch := decide) only [m35,m34,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  exact ⟨m35,h34,l35,r35_2,r35_9,r35_18,r35_19,r35_22,r35_20,r35_5,rfl⟩

end Libp2p.ShellBind.RISCV64
