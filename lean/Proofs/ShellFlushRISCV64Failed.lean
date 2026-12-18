import Proofs.ShellFlushRISCV64Memory
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doFailed (b : Boundary p s base state stop) (live : Live p s base t 62)
    {sent rc : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in20 : t.regs.get? .x20 = some (word state.used))
    (in19 : t.regs.get? .x19 = some (sent))
    (in10 : t.regs.get? .x10 = some (rc))
    : ∃ u, Prefix p base stop state t ([event base 62]) u ∧
      Live p s base u 63 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x20 = some (word state.used) ∧
      u.regs.get? .x19 = some (sent) ∧
      u.regs.get? .x21 = some ((0#64 - rc)) ∧
      u.mem = t.mem := by
  let m62 := t
  have l62 : Live p s base m62 62 := live
  have r62_10 : m62.regs.get? .x10 = some (rc) := by
    simp (disch := decide) only [m62,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in10]
  have h62 := op62 b l62 r62_10
  let m63 := writeAdvanced base 62 m62 .x21 ((0#64 - rc))
  have l63 : Live p s base m63 63 := l62.written .x21 _ rfl rfl
  change Prefix p base stop state m62 [event base 62] m63 at h62
  have r63_2 : m63.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m63,m62,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in10]
  have r63_9 : m63.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m63,m62,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in10]
  have r63_18 : m63.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m63,m62,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in10]
  have r63_20 : m63.regs.get? .x20 = some (word state.used) := by
    simp (disch := decide) only [m63,m62,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in10]
  have r63_19 : m63.regs.get? .x19 = some (sent) := by
    simp (disch := decide) only [m63,m62,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in10]
  have r63_21 : m63.regs.get? .x21 = some ((0#64 - rc)) := by
    simp (disch := decide) only [m63,m62,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in10]
  exact ⟨m63,h62,l63,r63_2,r63_9,r63_18,r63_20,r63_19,r63_21,rfl⟩

end Libp2p.ShellFlush.RISCV64
