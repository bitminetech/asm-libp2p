import Proofs.ShellFlushRISCV64Memory
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doLength (b : Boundary p s base state stop) (live : Live p s base t 9)
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (val9 : mappedBytes (p.view t) (state.ctx+24#64) 8 = word state.used)
    : ∃ u, Prefix p base stop state t ([event base 9 (some ((state.ctx+24#64),8))]) u ∧
      Live p s base u 10 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x20 = some (word state.used) ∧
      u.mem = t.mem := by
  let m9 := t
  have l9 : Live p s base m9 9 := live
  have r9_9 : m9.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m9,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18]
  have h9 := field_prefix b l9.stable l9.image 9 l9.pc
    (ptr := state.ctx) (address := (state.ctx+24#64)) (.Regidx 20) (.Regidx 9) 24 rfl rfl
    (loan := (.wordAt (entrySlot b 24 (by decide) (by decide)))) (entrySlot b 24 (by decide) (by decide)).aligned
    (fun u regs => reg9 u _ (prep_read r9_9 regs (by decide))) .x20 rfl (by decide) put20
  have v9 : mappedBytes (p.view m9) (state.ctx+24#64) 8 = word state.used := val9
  rw [v9, observe9 _ _ _ r9_9] at h9
  let m10 := writeAdvanced base 9 m9 .x20 (word state.used)
  have l10 : Live p s base m10 10 := l9.written .x20 _ rfl rfl
  change Prefix p base stop state m9 [event base 9 (some ((state.ctx+24#64),8))] m10 at h9
  have r10_2 : m10.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m10,m9,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18]
  have r10_9 : m10.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m10,m9,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18]
  have r10_18 : m10.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m10,m9,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18]
  have r10_20 : m10.regs.get? .x20 = some (word state.used) := by
    simp (disch := decide) only [m10,m9,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18]
  exact ⟨m10,h9,l10,r10_2,r10_9,r10_18,r10_20,rfl⟩

end Libp2p.ShellFlush.RISCV64
