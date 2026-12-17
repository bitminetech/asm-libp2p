import Proofs.ShellInitRISCV64Memory
namespace Libp2p.ShellInit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

open ShellLayout (Params rounded stride entriesOffset pollOffset)

theorem doReject (b : Boundary p s base state stop) (live : Live p s base t 5)
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in10 : t.regs.get? .x10 = some (2#64))
    : ∃ u, Prefix p base stop state t (rejectTrace base) u ∧
      Live p s base u 39 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x10 = some (2#64) ∧
      u.mem = t.mem := by
  let m5 := t
  have l5 : Live p s base m5 5 := live
  have r5_10 : m5.regs.get? .x10 = some (2#64) := by
    simp (disch := decide) only [m5,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in10]
  have h5 := branch5 b l5 r5_10
  rw [if_pos (by decide)] at h5
  let m6 := jumpAdvanced base 5 m5 (sitePC base 39)
  have l6 : Live p s base m6 39 := l5.jumped
  have r6_2 : m6.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m6,m5,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in10]
  have r6_10 : m6.regs.get? .x10 = some (2#64) := by
    simp (disch := decide) only [m6,m5,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in10]
  exact ⟨m6,h5,l6,r6_2,r6_10,rfl⟩

end Libp2p.ShellInit.RISCV64
