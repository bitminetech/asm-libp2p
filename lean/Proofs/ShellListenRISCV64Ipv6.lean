import Proofs.ShellListenRISCV64Memory
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doIpv6 (b : Boundary p s base state stop) (live : Live p s base t 24)
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.input))
    (in19 : t.regs.get? .x19 = some (state.result))
    : ∃ u, Prefix p base stop state t ([event base 24]) u ∧
      Live p s base u 25 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.input) ∧
      u.regs.get? .x19 = some (state.result) ∧
      u.regs.get? .x10 = some (10#64) ∧
      u.mem = t.mem := by
  let m24 := t
  have l24 : Live p s base m24 24 := live
  have h24 := op24 b l24
  let m25 := writeAdvanced base 24 m24 .x10 (10#64)
  have l25 : Live p s base m25 25 := l24.written .x10 _ rfl rfl
  change Prefix p base stop state m24 [event base 24] m25 at h24
  have r25_2 : m25.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m25,m24,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r25_9 : m25.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m25,m24,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r25_18 : m25.regs.get? .x18 = some (state.input) := by
    simp (disch := decide) only [m25,m24,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r25_19 : m25.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m25,m24,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r25_10 : m25.regs.get? .x10 = some (10#64) := by
    simp (disch := decide) only [m25,m24,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  exact ⟨m25,h24,l25,r25_2,r25_9,r25_18,r25_19,r25_10,rfl⟩

end Libp2p.ShellListen.RISCV64
