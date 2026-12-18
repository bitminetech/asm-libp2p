import Proofs.ShellFlushRISCV64Memory
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doSkip (b : Boundary p s base state stop) (live : Live p s base t 61)
    {sent remaining error : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in20 : t.regs.get? .x20 = some (remaining))
    (in19 : t.regs.get? .x19 = some (sent))
    (in21 : t.regs.get? .x21 = some (error))
    : ∃ u, Prefix p base stop state t ([event base 61]) u ∧
      Live p s base u 64 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x20 = some (remaining) ∧
      u.regs.get? .x19 = some (sent) ∧
      u.regs.get? .x21 = some (error) ∧
      u.mem = t.mem := by
  let m61 := t
  have l61 : Live p s base m61 61 := live
  have h61 := branch61 b l61
  let m62 := jumpAdvanced base 61 m61 (sitePC base 64)
  have l62 : Live p s base m62 64 := l61.jumped
  have r62_2 : m62.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m62,m61,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r62_9 : m62.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m62,m61,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r62_18 : m62.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m62,m61,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r62_20 : m62.regs.get? .x20 = some (remaining) := by
    simp (disch := decide) only [m62,m61,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r62_19 : m62.regs.get? .x19 = some (sent) := by
    simp (disch := decide) only [m62,m61,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r62_21 : m62.regs.get? .x21 = some (error) := by
    simp (disch := decide) only [m62,m61,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  exact ⟨m62,h61,l62,r62_2,r62_9,r62_18,r62_20,r62_19,r62_21,rfl⟩

end Libp2p.ShellFlush.RISCV64
