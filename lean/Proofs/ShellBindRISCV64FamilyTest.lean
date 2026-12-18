import Proofs.ShellBindRISCV64Memory
namespace Libp2p.ShellBind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doFamilyTest (b : Boundary p s base state stop) (live : Live p s base t 21)
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.input))
    (in19 : t.regs.get? .x19 = some (state.result))
    (val21 : mappedBytes (p.view t) state.input 8 = state.request.address.family)
    : ∃ u, Prefix p base stop state t ([event base 21 (some (state.input,8)),event base 22,event base 23]) u ∧
      Live p s base u 24 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.input) ∧
      u.regs.get? .x19 = some (state.result) ∧
      u.regs.get? .x5 = some (state.request.address.family) ∧
      u.regs.get? .x6 = some (6#64) ∧
      u.regs.get? .x10 = some (2#64) ∧
      u.mem = t.mem := by
  let m21 := t
  have l21 : Live p s base m21 21 := live
  have r21_18 : m21.regs.get? .x18 = some (state.input) := by
    simp (disch := decide) only [m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have h21 := field_prefix b l21.stable l21.image 21 l21.pc
    (ptr := state.input) (address := state.input) (.Regidx 5) (.Regidx 18) 0 rfl (BitVec.add_zero _)
    (loan := (.wordAt (inputSlot b))) (inputSlot b).aligned
    (fun u regs => reg18 u _ (prep_read r21_18 regs (by decide))) .x5 rfl (by decide) put5
  have v21 : mappedBytes (p.view m21) state.input 8 = state.request.address.family := val21
  rw [v21, observe21 _ _ _ r21_18] at h21
  let m22 := writeAdvanced base 21 m21 .x5 (state.request.address.family)
  have l22 : Live p s base m22 22 := l21.written .x5 _ rfl rfl
  change Prefix p base stop state m21 [event base 21 (some (state.input,8))] m22 at h21
  have h22 := op22 b l22
  let m23 := writeAdvanced base 22 m22 .x10 (2#64)
  have l23 : Live p s base m23 23 := l22.written .x10 _ rfl rfl
  change Prefix p base stop state m22 [event base 22] m23 at h22
  have h23 := op23 b l23
  let m24 := writeAdvanced base 23 m23 .x6 (6#64)
  have l24 : Live p s base m24 24 := l23.written .x6 _ rfl rfl
  change Prefix p base stop state m23 [event base 23] m24 at h23
  have r24_2 : m24.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r24_9 : m24.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r24_18 : m24.regs.get? .x18 = some (state.input) := by
    simp (disch := decide) only [m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r24_19 : m24.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r24_5 : m24.regs.get? .x5 = some (state.request.address.family) := by
    simp (disch := decide) only [m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r24_6 : m24.regs.get? .x6 = some (6#64) := by
    simp (disch := decide) only [m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r24_10 : m24.regs.get? .x10 = some (2#64) := by
    simp (disch := decide) only [m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  exact ⟨m24,h21.append (h22.append (h23)),l24,r24_2,r24_9,r24_18,r24_19,r24_5,r24_6,r24_10,rfl⟩

end Libp2p.ShellBind.RISCV64
