import Proofs.ShellBindRISCV64Memory
namespace Libp2p.ShellBind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doIpv6 (b : Boundary p s base state stop) (live : Live p s base t 25)
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.input))
    (in19 : t.regs.get? .x19 = some (state.result))
    : ∃ u, Prefix p base stop state t ([event base 25]) u ∧
      Live p s base u 26 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.input) ∧
      u.regs.get? .x19 = some (state.result) ∧
      u.regs.get? .x10 = some (10#64) ∧
      u.mem = t.mem := by
  let m25 := t
  have l25 : Live p s base m25 25 := live
  have h25 := op25 b l25
  let m26 := writeAdvanced base 25 m25 .x10 (10#64)
  have l26 : Live p s base m26 26 := l25.written .x10 _ rfl rfl
  change Prefix p base stop state m25 [event base 25] m26 at h25
  have r26_2 : m26.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m26,m25,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r26_9 : m26.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m26,m25,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r26_18 : m26.regs.get? .x18 = some (state.input) := by
    simp (disch := decide) only [m26,m25,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r26_19 : m26.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m26,m25,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r26_10 : m26.regs.get? .x10 = some (10#64) := by
    simp (disch := decide) only [m26,m25,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  exact ⟨m26,h25,l26,r26_2,r26_9,r26_18,r26_19,r26_10,rfl⟩

end Libp2p.ShellBind.RISCV64
