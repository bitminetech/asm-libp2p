import Proofs.ShellInitRISCV64Memory
namespace Libp2p.ShellInit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

open ShellLayout (Params rounded stride entriesOffset pollOffset)

theorem doBeginfill (b : Boundary p s base state stop) (live : Live p s base t 5)
    {need : Word}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in10 : t.regs.get? .x10 = some (0#64))
    (val7 : mappedBytes (p.view t) (state.frame+48#64) 8 = state.ctx)
    (val8 : mappedBytes (p.view t) state.ctx 8 = state.size)
    (val9 : mappedBytes (p.view t) state.frame 8 = need)
    (cmp : ¬state.size.toNat < need.toNat)
    : ∃ u, Prefix p base stop state t (beginFillTrace base state) u ∧
      Live p s base u 14 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x11 = some (state.ctx) ∧
      u.regs.get? .x15 = some (18446744073709551615#64) ∧
      u.regs.get? .x16 = some (state.ctx + 40#64) ∧
      u.regs.get? .x17 = some (28#64) ∧
      u.mem = t.mem := by
  let m5 := t
  have l5 : Live p s base m5 5 := live
  have r5_10 : m5.regs.get? .x10 = some (0#64) := by
    simp (disch := decide) only [m5,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in10]
  have h5 := branch5 b l5 r5_10
  rw [if_neg (by simp)] at h5
  let m6 := fallthrough base 5 m5
  have l6 : Live p s base m6 6 := l5.fallen rfl
  have h6 := constant_prefix b l6.stable l6.image 6 l6.pc (.Regidx 10) .x10 (by decide) rfl 1 rfl put10
  rw [observe_quiet _ _ _ (by decide)] at h6
  let m7 := writeAdvanced base 6 m6 .x10 (1#64)
  have l7 : Live p s base m7 7 := l6.written .x10 _ rfl rfl
  change Prefix p base stop state m6 [event base 6] m7 at h6
  have r7_2 : m7.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m7,m6,m5,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in10]
  have h7 := field_prefix b l7.stable l7.image 7 l7.pc
    (ptr := state.frame) (address := (state.frame+48#64)) (.Regidx 11) (.Regidx 2) 48 rfl rfl
    (loan := (.stack 48 (by decide) (by decide))) (scratch b 48 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r7_2 regs (by decide))) .x11 rfl (by decide) put11
  have v7 : mappedBytes (p.view m7) (state.frame+48#64) 8 = state.ctx := val7
  rw [v7, observe7 _ _ _ r7_2] at h7
  let m8 := writeAdvanced base 7 m7 .x11 (state.ctx)
  have l8 : Live p s base m8 8 := l7.written .x11 _ rfl rfl
  change Prefix p base stop state m7 [event base 7 (some ((state.frame+48#64),8))] m8 at h7
  have r8_11 : m8.regs.get? .x11 = some (state.ctx) := by
    simp (disch := decide) only [m8,m7,m6,m5,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in10]
  have h8 := field_prefix b l8.stable l8.image 8 l8.pc
    (ptr := state.ctx) (address := state.ctx) (.Regidx 12) (.Regidx 11) 0 rfl (BitVec.add_zero _)
    (loan := .header) b.stateAligned
    (fun u regs => reg11 u _ (prep_read r8_11 regs (by decide))) .x12 rfl (by decide) put12
  have v8 : mappedBytes (p.view m8) state.ctx 8 = state.size := val8
  rw [v8, observe8 _ _ _ r8_11] at h8
  let m9 := writeAdvanced base 8 m8 .x12 (state.size)
  have l9 : Live p s base m9 9 := l8.written .x12 _ rfl rfl
  change Prefix p base stop state m8 [event base 8 (some (state.ctx,8))] m9 at h8
  have r9_2 : m9.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in10]
  have h9 := field_prefix b l9.stable l9.image 9 l9.pc
    (ptr := state.frame) (address := state.frame) (.Regidx 13) (.Regidx 2) 0 rfl (BitVec.add_zero _)
    (loan := (by simpa [word] using (Borrowed.stack (state:=state) 0 (by decide) (by decide)))) (stackAlign b)
    (fun u regs => reg2 u _ (prep_read r9_2 regs (by decide))) .x13 rfl (by decide) put13
  have v9 : mappedBytes (p.view m9) state.frame 8 = need := val9
  rw [v9, observe9 _ _ _ r9_2] at h9
  let m10 := writeAdvanced base 9 m9 .x13 (need)
  have l10 : Live p s base m10 10 := l9.written .x13 _ rfl rfl
  change Prefix p base stop state m9 [event base 9 (some (state.frame,8))] m10 at h9
  have r10_12 : m10.regs.get? .x12 = some (state.size) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in10]
  have r10_13 : m10.regs.get? .x13 = some (need) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in10]
  have h10 := branch10 b l10 r10_12 r10_13
  rw [if_neg cmp] at h10
  let m11 := fallthrough base 10 m10
  have l11 : Live p s base m11 11 := l10.fallen rfl
  have h11 := constant_prefix b l11.stable l11.image 11 l11.pc (.Regidx 15) .x15 (by decide) rfl 4095 rfl put15
  rw [observe_quiet _ _ _ (by decide)] at h11
  let m12 := writeAdvanced base 11 m11 .x15 (18446744073709551615#64)
  have l12 : Live p s base m12 12 := l11.written .x15 _ rfl rfl
  change Prefix p base stop state m11 [event base 11] m12 at h11
  have r12_11 : m12.regs.get? .x11 = some (state.ctx) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in10]
  have h12 := op12 b l12 r12_11
  let m13 := writeAdvanced base 12 m12 .x16 (state.ctx + 40#64)
  have l13 : Live p s base m13 13 := l12.written .x16 _ rfl rfl
  change Prefix p base stop state m12 [event base 12] m13 at h12
  have h13 := constant_prefix b l13.stable l13.image 13 l13.pc (.Regidx 17) .x17 (by decide) rfl 28 rfl put17
  rw [observe_quiet _ _ _ (by decide)] at h13
  let m14 := writeAdvanced base 13 m13 .x17 (28#64)
  have l14 : Live p s base m14 14 := l13.written .x17 _ rfl rfl
  change Prefix p base stop state m13 [event base 13] m14 at h13
  have r14_2 : m14.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in10]
  have r14_11 : m14.regs.get? .x11 = some (state.ctx) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in10]
  have r14_15 : m14.regs.get? .x15 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in10]
  have r14_16 : m14.regs.get? .x16 = some (state.ctx + 40#64) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in10]
  have r14_17 : m14.regs.get? .x17 = some (28#64) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in10]
  exact ⟨m14,h5.append (h6.append (h7.append (h8.append (h9.append (h10.append (h11.append (h12.append (h13)))))))),l14,r14_2,r14_11,r14_15,r14_16,r14_17,rfl⟩

end Libp2p.ShellInit.RISCV64
