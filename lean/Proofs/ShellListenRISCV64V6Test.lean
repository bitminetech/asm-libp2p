import Proofs.ShellListenRISCV64Memory
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doV6Test (b : Boundary p s base state stop) (live : Live p s base t 42)
    {fd dom : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.input))
    (in19 : t.regs.get? .x19 = some (state.result))
    (in22 : t.regs.get? .x22 = some (fd))
    (in20 : t.regs.get? .x20 = some (dom))
    : ∃ u, Prefix p base stop state t ([event base 42]) u ∧
      Live p s base u 43 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.input) ∧
      u.regs.get? .x19 = some (state.result) ∧
      u.regs.get? .x22 = some (fd) ∧
      u.regs.get? .x20 = some (dom) ∧
      u.regs.get? .x5 = some (10#64) ∧
      u.mem = t.mem := by
  let m42 := t
  have l42 : Live p s base m42 42 := live
  have h42 := op42 b l42
  let m43 := writeAdvanced base 42 m42 .x5 (10#64)
  have l43 : Live p s base m43 43 := l42.written .x5 _ rfl rfl
  change Prefix p base stop state m42 [event base 42] m43 at h42
  have r43_2 : m43.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m43,m42,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  have r43_9 : m43.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m43,m42,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  have r43_18 : m43.regs.get? .x18 = some (state.input) := by
    simp (disch := decide) only [m43,m42,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  have r43_19 : m43.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m43,m42,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  have r43_22 : m43.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m43,m42,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  have r43_20 : m43.regs.get? .x20 = some (dom) := by
    simp (disch := decide) only [m43,m42,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  have r43_5 : m43.regs.get? .x5 = some (10#64) := by
    simp (disch := decide) only [m43,m42,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  exact ⟨m43,h42,l43,r43_2,r43_9,r43_18,r43_19,r43_22,r43_20,r43_5,rfl⟩

end Libp2p.ShellListen.RISCV64
