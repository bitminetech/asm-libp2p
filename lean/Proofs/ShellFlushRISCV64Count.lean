import Proofs.ShellFlushRISCV64Memory
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doCount (b : Boundary p s base state stop) (live : Live p s base t 50)
    {sent remaining error : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in20 : t.regs.get? .x20 = some (remaining))
    (in19 : t.regs.get? .x19 = some (sent))
    (in21 : t.regs.get? .x21 = some (error))
    : ∃ u, Prefix p base stop state t ([event base 50 (some ((state.ctx+24#64),8))]) u ∧
      Live p s base u 51 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x20 = some (remaining) ∧
      u.regs.get? .x19 = some (sent) ∧
      u.regs.get? .x21 = some (error) ∧
      u.mem = (store p t (state.ctx+24#64) (remaining)).mem := by
  let m50 := t
  have l50 : Live p s base m50 50 := live
  have r50_9 : m50.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m50,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r50_20 : m50.regs.get? .x20 = some (remaining) := by
    simp (disch := decide) only [m50,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have slot50 : Slot state (state.ctx+24#64) := (entrySlot b 24 (by decide) (by decide))
  have h50 := store_prefix b slot50 50 l50 (word := remaining) (ptr := state.ctx)
    (.Regidx 20) (.Regidx 9) 24 rfl rfl
    (fun u regs => reg9 u _ (prep_read r50_9 regs (by decide)))
    (fun u regs => reg20 u _ (prep_read r50_20 regs (by decide)))
  rw [observe50 _ _ _ r50_9] at h50
  let m51 := stored 50 base (p.physical (state.ctx+24#64)) (remaining) m50
  have l51 : Live p s base m51 51 := l50.stored_next b slot50 _ rfl
  have mem50 := stored_memory (p:=p) (t:=m50) 50 base (state.ctx+24#64) (remaining) (show m50.mem = t.mem from rfl)
  have r51_2 : m51.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m51,m50,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r51_9 : m51.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m51,m50,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r51_18 : m51.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m51,m50,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r51_20 : m51.regs.get? .x20 = some (remaining) := by
    simp (disch := decide) only [m51,m50,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r51_19 : m51.regs.get? .x19 = some (sent) := by
    simp (disch := decide) only [m51,m50,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r51_21 : m51.regs.get? .x21 = some (error) := by
    simp (disch := decide) only [m51,m50,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  exact ⟨m51,h50,l51,r51_2,r51_9,r51_18,r51_20,r51_19,r51_21,mem50⟩

end Libp2p.ShellFlush.RISCV64
