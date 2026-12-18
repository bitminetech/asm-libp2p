import Proofs.ShellAcceptPendingRISCV64Memory
namespace Libp2p.ShellAcceptPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doListener (b : Boundary p s base state stop) (live : Live p s base t 10)
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in12 : t.regs.get? .x12 = some (state.listenerPtr))
    (val10 : mappedBytes (p.view t) state.listenerPtr 8 = state.request.listener)
    : ∃ u, Prefix p base stop state t ([event base 10 (some (state.listenerPtr,8))]) u ∧
      Live p s base u 11 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x19 = some (state.request.listener) ∧
      u.mem = t.mem := by
  let m10 := t
  have l10 : Live p s base m10 10 := live
  have r10_12 : m10.regs.get? .x12 = some (state.listenerPtr) := by
    simp (disch := decide) only [m10,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in12]
  have h10 := field_prefix b l10.stable l10.image 10 l10.pc
    (ptr := state.listenerPtr) (address := state.listenerPtr) (.Regidx 19) (.Regidx 12) 0 rfl (BitVec.add_zero _)
    (loan := (.wordAt (listenerSlot b))) (listenerSlot b).aligned
    (fun u regs => reg12 u _ (prep_read r10_12 regs (by decide))) .x19 rfl (by decide) put19
  have v10 : mappedBytes (p.view m10) state.listenerPtr 8 = state.request.listener := val10
  rw [v10, observe10 _ _ _ r10_12] at h10
  let m11 := writeAdvanced base 10 m10 .x19 (state.request.listener)
  have l11 : Live p s base m11 11 := l10.written .x19 _ rfl rfl
  change Prefix p base stop state m10 [event base 10 (some (state.listenerPtr,8))] m11 at h10
  have r11_2 : m11.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m11,m10,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in12]
  have r11_9 : m11.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m11,m10,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in12]
  have r11_18 : m11.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m11,m10,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in12]
  have r11_19 : m11.regs.get? .x19 = some (state.request.listener) := by
    simp (disch := decide) only [m11,m10,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in12]
  exact ⟨m11,h10,l11,r11_2,r11_9,r11_18,r11_19,rfl⟩

end Libp2p.ShellAcceptPending.RISCV64
