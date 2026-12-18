import Proofs.ShellListenRISCV64Memory
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doFamilyTest (b : Boundary p s base state stop) (live : Live p s base t 20)
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.input))
    (in19 : t.regs.get? .x19 = some (state.result))
    (val20 : mappedBytes (p.view t) state.input 8 = state.request.address.family)
    : ∃ u, Prefix p base stop state t ([event base 20 (some (state.input,8)),event base 21,event base 22]) u ∧
      Live p s base u 23 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.input) ∧
      u.regs.get? .x19 = some (state.result) ∧
      u.regs.get? .x5 = some (state.request.address.family) ∧
      u.regs.get? .x6 = some (6#64) ∧
      u.regs.get? .x10 = some (2#64) ∧
      u.mem = t.mem := by
  let m20 := t
  have l20 : Live p s base m20 20 := live
  have r20_18 : m20.regs.get? .x18 = some (state.input) := by
    simp (disch := decide) only [m20,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have h20 := field_prefix b l20.stable l20.image 20 l20.pc
    (ptr := state.input) (address := state.input) (.Regidx 5) (.Regidx 18) 0 rfl (BitVec.add_zero _)
    (loan := (.wordAt (inputSlot b))) (inputSlot b).aligned
    (fun u regs => reg18 u _ (prep_read r20_18 regs (by decide))) .x5 rfl (by decide) put5
  have v20 : mappedBytes (p.view m20) state.input 8 = state.request.address.family := val20
  rw [v20, observe20 _ _ _ r20_18] at h20
  let m21 := writeAdvanced base 20 m20 .x5 (state.request.address.family)
  have l21 : Live p s base m21 21 := l20.written .x5 _ rfl rfl
  change Prefix p base stop state m20 [event base 20 (some (state.input,8))] m21 at h20
  have h21 := op21 b l21
  let m22 := writeAdvanced base 21 m21 .x10 (2#64)
  have l22 : Live p s base m22 22 := l21.written .x10 _ rfl rfl
  change Prefix p base stop state m21 [event base 21] m22 at h21
  have h22 := op22 b l22
  let m23 := writeAdvanced base 22 m22 .x6 (6#64)
  have l23 : Live p s base m23 23 := l22.written .x6 _ rfl rfl
  change Prefix p base stop state m22 [event base 22] m23 at h22
  have r23_2 : m23.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m23,m22,m21,m20,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r23_9 : m23.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m23,m22,m21,m20,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r23_18 : m23.regs.get? .x18 = some (state.input) := by
    simp (disch := decide) only [m23,m22,m21,m20,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r23_19 : m23.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m23,m22,m21,m20,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r23_5 : m23.regs.get? .x5 = some (state.request.address.family) := by
    simp (disch := decide) only [m23,m22,m21,m20,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r23_6 : m23.regs.get? .x6 = some (6#64) := by
    simp (disch := decide) only [m23,m22,m21,m20,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r23_10 : m23.regs.get? .x10 = some (2#64) := by
    simp (disch := decide) only [m23,m22,m21,m20,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  exact ⟨m23,h20.append (h21.append (h22)),l23,r23_2,r23_9,r23_18,r23_19,r23_5,r23_6,r23_10,rfl⟩

end Libp2p.ShellListen.RISCV64
