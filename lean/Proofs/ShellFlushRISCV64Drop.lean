import Proofs.ShellFlushRISCV64Memory
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doDrop (b : Boundary p s base state stop) (live : Live p s base t 64)
    {sent remaining error : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in20 : t.regs.get? .x20 = some (remaining))
    (in19 : t.regs.get? .x19 = some (sent))
    (in21 : t.regs.get? .x21 = some (error))
    : ∃ u, Prefix p base stop state t ([event base 64,event base 65,event base 66,event base 67 (some ((state.frame+112#64),8)),event base 68]) u ∧
      Live p s base u 69 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x20 = some (remaining) ∧
      u.regs.get? .x19 = some (sent) ∧
      u.regs.get? .x21 = some (error) ∧
      u.regs.get? .x10 = some (state.ctx) ∧
      u.regs.get? .x11 = some (state.events) ∧
      u.regs.get? .x12 = some ((state.frame + 112#64)) ∧
      u.mem = (store p t (state.frame+112#64) (error)).mem := by
  let m64 := t
  have l64 : Live p s base m64 64 := live
  have r64_9 : m64.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m64,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have h64 := op64 b l64 r64_9
  rw [BitVec.add_zero] at h64
  let m65 := writeAdvanced base 64 m64 .x10 (state.ctx)
  have l65 : Live p s base m65 65 := l64.written .x10 _ rfl rfl
  change Prefix p base stop state m64 [event base 64] m65 at h64
  have r65_18 : m65.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m65,m64,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have h65 := op65 b l65 r65_18
  rw [BitVec.add_zero] at h65
  let m66 := writeAdvanced base 65 m65 .x11 (state.events)
  have l66 : Live p s base m66 66 := l65.written .x11 _ rfl rfl
  change Prefix p base stop state m65 [event base 65] m66 at h65
  have r66_21 : m66.regs.get? .x21 = some (error) := by
    simp (disch := decide) only [m66,m65,m64,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have h66 := op66 b l66 r66_21
  rw [BitVec.add_zero] at h66
  let m67 := writeAdvanced base 66 m66 .x12 (error)
  have l67 : Live p s base m67 67 := l66.written .x12 _ rfl rfl
  change Prefix p base stop state m66 [event base 66] m67 at h66
  have r67_2 : m67.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m67,m66,m65,m64,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r67_12 : m67.regs.get? .x12 = some (error) := by
    simp (disch := decide) only [m67,m66,m65,m64,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have slot67 : Slot state (state.frame+112#64) := (scratch b 112 (by decide) (by decide))
  have h67 := store_prefix b slot67 67 l67 (word := error) (ptr := state.frame)
    (.Regidx 12) (.Regidx 2) 112 rfl rfl
    (fun u regs => reg2 u _ (prep_read r67_2 regs (by decide)))
    (fun u regs => reg12 u _ (prep_read r67_12 regs (by decide)))
  rw [observe67 _ _ _ r67_2] at h67
  let m68 := stored 67 base (p.physical (state.frame+112#64)) (error) m67
  have l68 : Live p s base m68 68 := l67.stored_next b slot67 _ rfl
  have mem67 := stored_memory (p:=p) (t:=m67) 67 base (state.frame+112#64) (error) (show m67.mem = t.mem from rfl)
  have r68_2 : m68.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m68,m67,m66,m65,m64,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have h68 := op68 b l68 r68_2
  let m69 := writeAdvanced base 68 m68 .x12 ((state.frame + 112#64))
  have l69 : Live p s base m69 69 := l68.written .x12 _ rfl rfl
  change Prefix p base stop state m68 [event base 68] m69 at h68
  have r69_2 : m69.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m69,m68,m67,m66,m65,m64,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r69_9 : m69.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m69,m68,m67,m66,m65,m64,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r69_18 : m69.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m69,m68,m67,m66,m65,m64,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r69_20 : m69.regs.get? .x20 = some (remaining) := by
    simp (disch := decide) only [m69,m68,m67,m66,m65,m64,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r69_19 : m69.regs.get? .x19 = some (sent) := by
    simp (disch := decide) only [m69,m68,m67,m66,m65,m64,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r69_21 : m69.regs.get? .x21 = some (error) := by
    simp (disch := decide) only [m69,m68,m67,m66,m65,m64,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r69_10 : m69.regs.get? .x10 = some (state.ctx) := by
    simp (disch := decide) only [m69,m68,m67,m66,m65,m64,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r69_11 : m69.regs.get? .x11 = some (state.events) := by
    simp (disch := decide) only [m69,m68,m67,m66,m65,m64,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r69_12 : m69.regs.get? .x12 = some ((state.frame + 112#64)) := by
    simp (disch := decide) only [m69,m68,m67,m66,m65,m64,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  exact ⟨m69,h64.append (h65.append (h66.append (h67.append (h68)))),l69,r69_2,r69_9,r69_18,r69_20,r69_19,r69_21,r69_10,r69_11,r69_12,mem67⟩

end Libp2p.ShellFlush.RISCV64
