import Proofs.ShellFlushRISCV64Memory
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doReply (b : Boundary p s base state stop) (live : Live p s base t 31)
    {sent rc : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in20 : t.regs.get? .x20 = some (word state.used))
    (in19 : t.regs.get? .x19 = some (sent))
    (in21 : t.regs.get? .x21 = some (0#64))
    (in10 : t.regs.get? .x10 = some (rc))
    : ∃ u, Prefix p base stop state t ([event base 31]) u ∧
      Live p s base u 32 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x20 = some (word state.used) ∧
      u.regs.get? .x19 = some (sent) ∧
      u.regs.get? .x21 = some (0#64) ∧
      u.regs.get? .x10 = some (rc) ∧
      u.regs.get? .x31 = some (18446744073709551605#64) ∧
      u.mem = t.mem := by
  let m31 := t
  have l31 : Live p s base m31 31 := live
  have h31 := op31 b l31
  let m32 := writeAdvanced base 31 m31 .x31 (18446744073709551605#64)
  have l32 : Live p s base m32 32 := l31.written .x31 _ rfl rfl
  change Prefix p base stop state m31 [event base 31] m32 at h31
  have r32_2 : m32.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21,in10]
  have r32_9 : m32.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21,in10]
  have r32_18 : m32.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21,in10]
  have r32_20 : m32.regs.get? .x20 = some (word state.used) := by
    simp (disch := decide) only [m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21,in10]
  have r32_19 : m32.regs.get? .x19 = some (sent) := by
    simp (disch := decide) only [m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21,in10]
  have r32_21 : m32.regs.get? .x21 = some (0#64) := by
    simp (disch := decide) only [m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21,in10]
  have r32_10 : m32.regs.get? .x10 = some (rc) := by
    simp (disch := decide) only [m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21,in10]
  have r32_31 : m32.regs.get? .x31 = some (18446744073709551605#64) := by
    simp (disch := decide) only [m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21,in10]
  exact ⟨m32,h31,l32,r32_2,r32_9,r32_18,r32_20,r32_19,r32_21,r32_10,r32_31,rfl⟩

end Libp2p.ShellFlush.RISCV64
