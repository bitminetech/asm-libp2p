import Proofs.ShellFlushRISCV64Memory
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doCredit (b : Boundary p s base state stop) (live : Live p s base t 35)
    {sent rc : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in20 : t.regs.get? .x20 = some (word state.used))
    (in19 : t.regs.get? .x19 = some (sent))
    (in21 : t.regs.get? .x21 = some (0#64))
    (in10 : t.regs.get? .x10 = some (rc))
    : ∃ u, Prefix p base stop state t ([event base 35]) u ∧
      Live p s base u 36 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x20 = some (word state.used) ∧
      u.regs.get? .x19 = some ((sent + rc)) ∧
      u.regs.get? .x21 = some (0#64) ∧
      u.mem = t.mem := by
  let m35 := t
  have l35 : Live p s base m35 35 := live
  have r35_19 : m35.regs.get? .x19 = some (sent) := by
    simp (disch := decide) only [m35,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21,in10]
  have r35_10 : m35.regs.get? .x10 = some (rc) := by
    simp (disch := decide) only [m35,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21,in10]
  have h35 := op35 b l35 r35_19 r35_10
  let m36 := writeAdvanced base 35 m35 .x19 ((sent + rc))
  have l36 : Live p s base m36 36 := l35.written .x19 _ rfl rfl
  change Prefix p base stop state m35 [event base 35] m36 at h35
  have r36_2 : m36.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m36,m35,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21,in10]
  have r36_9 : m36.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m36,m35,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21,in10]
  have r36_18 : m36.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m36,m35,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21,in10]
  have r36_20 : m36.regs.get? .x20 = some (word state.used) := by
    simp (disch := decide) only [m36,m35,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21,in10]
  have r36_19 : m36.regs.get? .x19 = some ((sent + rc)) := by
    simp (disch := decide) only [m36,m35,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21,in10]
  have r36_21 : m36.regs.get? .x21 = some (0#64) := by
    simp (disch := decide) only [m36,m35,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21,in10]
  exact ⟨m36,h35,l36,r36_2,r36_9,r36_18,r36_20,r36_19,r36_21,rfl⟩

end Libp2p.ShellFlush.RISCV64
