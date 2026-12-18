import Proofs.ShellUdpReadRISCV64Memory
namespace Libp2p.ShellUdpRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doIndex (b : Boundary p s base state stop) (live : Live p s base t 10)
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in12 : t.regs.get? .x12 = some (state.index))
    (val10 : mappedBytes (p.view t) state.index 8 = word state.request.index)
    (val14 : mappedBytes (p.view t) state.socketPtr 8 = state.request.socket)
    : ∃ u, Prefix p base stop state t ([event base 10 (some (state.index,8)),event base 11,event base 12,event base 13,event base 14 (some (state.socketPtr,8))]) u ∧
      Live p s base u 15 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x19 = some (word state.request.index) ∧
      u.regs.get? .x20 = some (state.request.socket) ∧
      u.mem = t.mem := by
  let m10 := t
  have l10 : Live p s base m10 10 := live
  have r10_12 : m10.regs.get? .x12 = some (state.index) := by
    simp (disch := decide) only [m10,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in12]
  have h10 := field_prefix b l10.stable l10.image 10 l10.pc
    (ptr := state.index) (address := state.index) (.Regidx 19) (.Regidx 12) 0 rfl (BitVec.add_zero _)
    (loan := (.indexAt)) b.indexAligned
    (fun u regs => reg12 u _ (prep_read r10_12 regs (by decide))) .x19 rfl (by decide) put19
  have v10 : mappedBytes (p.view m10) state.index 8 = word state.request.index := val10
  rw [v10, observe10 _ _ _ r10_12] at h10
  let m11 := writeAdvanced base 10 m10 .x19 (word state.request.index)
  have l11 : Live p s base m11 11 := l10.written .x19 _ rfl rfl
  change Prefix p base stop state m10 [event base 10 (some (state.index,8))] m11 at h10
  have r11_9 : m11.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m11,m10,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in12]
  have h11 := op11 b l11 r11_9
  let m12 := writeAdvanced base 11 m11 .x5 ((state.ctx + 104#64))
  have l12 : Live p s base m12 12 := l11.written .x5 _ rfl rfl
  change Prefix p base stop state m11 [event base 11] m12 at h11
  have r12_19 : m12.regs.get? .x19 = some (word state.request.index) := by
    simp (disch := decide) only [m12,m11,m10,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in12]
  have h12 := op12 b l12 r12_19
  let m13 := writeAdvanced base 12 m12 .x6 ((word state.request.index <<< (3 : Nat)))
  have l13 : Live p s base m13 13 := l12.written .x6 _ rfl rfl
  change Prefix p base stop state m12 [event base 12] m13 at h12
  have r13_5 : m13.regs.get? .x5 = some ((state.ctx + 104#64)) := by
    simp (disch := decide) only [m13,m12,m11,m10,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in12]
  have r13_6 : m13.regs.get? .x6 = some ((word state.request.index <<< (3 : Nat))) := by
    simp (disch := decide) only [m13,m12,m11,m10,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in12]
  have h13 := op13 b l13 r13_5 r13_6
  let m14 := writeAdvanced base 13 m13 .x5 (((state.ctx + 104#64) + (word state.request.index <<< (3 : Nat))))
  have l14 : Live p s base m14 14 := l13.written .x5 _ rfl rfl
  change Prefix p base stop state m13 [event base 13] m14 at h13
  have r14_5 : m14.regs.get? .x5 = some (((state.ctx + 104#64) + (word state.request.index <<< (3 : Nat)))) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in12]
  have h14 := field_prefix b l14.stable l14.image 14 l14.pc
    (ptr := ((state.ctx + 104#64) + (word state.request.index <<< (3 : Nat)))) (address := state.socketPtr) (.Regidx 20) (.Regidx 5) 0 rfl (BitVec.add_zero _)
    (loan := (.wordAt (socketSlot b))) (socketSlot b).aligned
    (fun u regs => reg5 u _ (prep_read r14_5 regs (by decide))) .x20 rfl (by decide) put20
  have v14 : mappedBytes (p.view m14) state.socketPtr 8 = state.request.socket := val14
  rw [v14, observe14 _ _ _ r14_5] at h14
  let m15 := writeAdvanced base 14 m14 .x20 (state.request.socket)
  have l15 : Live p s base m15 15 := l14.written .x20 _ rfl rfl
  change Prefix p base stop state m14 [event base 14 (some (state.socketPtr,8))] m15 at h14
  have r15_2 : m15.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in12]
  have r15_9 : m15.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in12]
  have r15_18 : m15.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in12]
  have r15_19 : m15.regs.get? .x19 = some (word state.request.index) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in12]
  have r15_20 : m15.regs.get? .x20 = some (state.request.socket) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in12]
  exact ⟨m15,h10.append (h11.append (h12.append (h13.append (h14)))),l15,r15_2,r15_9,r15_18,r15_19,r15_20,rfl⟩

end Libp2p.ShellUdpRead.RISCV64
