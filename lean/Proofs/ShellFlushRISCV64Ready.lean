import Proofs.ShellFlushRISCV64Memory
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doReady (b : Boundary p s base state stop) (live : Live p s base t 19)
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in20 : t.regs.get? .x20 = some (word state.used))
    : ∃ u, Prefix p base stop state t ([event base 19,event base 20]) u ∧
      Live p s base u 21 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x20 = some (word state.used) ∧
      u.regs.get? .x19 = some (0#64) ∧
      u.regs.get? .x21 = some (0#64) ∧
      u.mem = t.mem := by
  let m19 := t
  have l19 : Live p s base m19 19 := live
  have h19 := op19 b l19
  let m20 := writeAdvanced base 19 m19 .x19 (0#64)
  have l20 : Live p s base m20 20 := l19.written .x19 _ rfl rfl
  change Prefix p base stop state m19 [event base 19] m20 at h19
  have h20 := op20 b l20
  let m21 := writeAdvanced base 20 m20 .x21 (0#64)
  have l21 : Live p s base m21 21 := l20.written .x21 _ rfl rfl
  change Prefix p base stop state m20 [event base 20] m21 at h20
  have r21_2 : m21.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m21,m20,m19,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20]
  have r21_9 : m21.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m21,m20,m19,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20]
  have r21_18 : m21.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m21,m20,m19,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20]
  have r21_20 : m21.regs.get? .x20 = some (word state.used) := by
    simp (disch := decide) only [m21,m20,m19,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20]
  have r21_19 : m21.regs.get? .x19 = some (0#64) := by
    simp (disch := decide) only [m21,m20,m19,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20]
  have r21_21 : m21.regs.get? .x21 = some (0#64) := by
    simp (disch := decide) only [m21,m20,m19,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20]
  exact ⟨m21,h19.append (h20),l21,r21_2,r21_9,r21_18,r21_20,r21_19,r21_21,rfl⟩

end Libp2p.ShellFlush.RISCV64
