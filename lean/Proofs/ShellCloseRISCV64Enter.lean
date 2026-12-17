import Proofs.ShellCloseRISCV64Memory
namespace Libp2p.ShellClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doEnter (b : Boundary p s base state stop) (live : Live p s base t 0)
    (in1 : t.regs.get? .x1 = some (stop))
    (in2 : t.regs.get? .x2 = some (state.sp))
    (in10 : t.regs.get? .x10 = some (state.ctx))
    (cap : 264 ≤ state.size.toNat)
    : ∃ u, Prefix p base stop state t ([event base 0,event base 1 (some ((state.frame+56#64),8)),event base 2 (some ((state.frame+16#64),8)),event base 3 (some ((state.ctx+32#64),8)),event base 4 (some ((state.ctx+96#64),8)),event base 5,event base 6,event base 7]) u ∧
      Live p s base u 8 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x16 = some (state.ctx + 40#64) ∧
      u.regs.get? .x17 = some (24#64) ∧
      u.regs.get? .x14 = some (0#64) ∧
      u.mem = (store p (store p (store p (store p t (state.frame+56#64) (stop)) (state.frame+16#64) (state.ctx)) (state.ctx+32#64) (0#64)) (state.ctx+96#64) (0#64)).mem := by
  let m0 := t
  have l0 : Live p s base m0 0 := live
  have r0_2 : m0.regs.get? .x2 = some (state.sp) := by
    simp (disch := decide) only [m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10]
  have h0 := op0 b l0 r0_2
  have delta : state.sp + 18446744073709551552#64 = state.frame := by rw [Args.frame,BitVec.sub_eq_add_neg];rfl
  rw [delta] at h0
  let m1 := writeAdvanced base 0 m0 .x2 (state.frame)
  have l1 : Live p s base m1 1 := l0.written .x2 _ rfl rfl
  change Prefix p base stop state m0 [event base 0] m1 at h0
  have r1_2 : m1.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10]
  have r1_1 : m1.regs.get? .x1 = some (stop) := by
    simp (disch := decide) only [m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10]
  have slot1 : Slot state (state.frame+56#64) := (scratch b 56 (by decide) (by decide))
  have h1 := store_prefix b slot1 1 l1 (word := stop) (ptr := state.frame)
    (.Regidx 1) (.Regidx 2) 56 rfl rfl
    (fun u regs => reg2 u _ (prep_read r1_2 regs (by decide)))
    (fun u regs => reg1 u _ (prep_read r1_1 regs (by decide)))
  rw [observe1 _ _ _ r1_2] at h1
  let m2 := stored 1 base (p.physical (state.frame+56#64)) (stop) m1
  have l2 : Live p s base m2 2 := l1.stored_next b slot1 _ rfl
  have mem1 := stored_memory (p:=p) (t:=m1) 1 base (state.frame+56#64) (stop) (show m1.mem = t.mem from rfl)
  have r2_2 : m2.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10]
  have r2_10 : m2.regs.get? .x10 = some (state.ctx) := by
    simp (disch := decide) only [m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10]
  have slot2 : Slot state (state.frame+16#64) := (scratch b 16 (by decide) (by decide))
  have h2 := store_prefix b slot2 2 l2 (word := state.ctx) (ptr := state.frame)
    (.Regidx 10) (.Regidx 2) 16 rfl rfl
    (fun u regs => reg2 u _ (prep_read r2_2 regs (by decide)))
    (fun u regs => reg10 u _ (prep_read r2_10 regs (by decide)))
  rw [observe2 _ _ _ r2_2] at h2
  let m3 := stored 2 base (p.physical (state.frame+16#64)) (state.ctx) m2
  have l3 : Live p s base m3 3 := l2.stored_next b slot2 _ rfl
  have mem2 := stored_memory (p:=p) (t:=m2) 2 base (state.frame+16#64) (state.ctx) mem1
  have r3_10 : m3.regs.get? .x10 = some (state.ctx) := by
    simp (disch := decide) only [m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10]
  have slot3 : Slot state (state.ctx+32#64) := (dataSlot b 32 (by omega) (by decide))
  have h3 := store_prefix b slot3 3 l3 (word := 0#64) (ptr := state.ctx)
    (.Regidx 0) (.Regidx 10) 32 rfl rfl
    (fun u regs => reg10 u _ (prep_read r3_10 regs (by decide)))
    (fun u _ => read_x0 u)
  rw [observe3 _ _ _ r3_10] at h3
  let m4 := stored 3 base (p.physical (state.ctx+32#64)) (0#64) m3
  have l4 : Live p s base m4 4 := l3.stored_next b slot3 _ rfl
  have mem3 := stored_memory (p:=p) (t:=m3) 3 base (state.ctx+32#64) (0#64) mem2
  have r4_10 : m4.regs.get? .x10 = some (state.ctx) := by
    simp (disch := decide) only [m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10]
  have slot4 : Slot state (state.ctx+96#64) := (dataSlot b 96 (by omega) (by decide))
  have h4 := store_prefix b slot4 4 l4 (word := 0#64) (ptr := state.ctx)
    (.Regidx 0) (.Regidx 10) 96 rfl rfl
    (fun u regs => reg10 u _ (prep_read r4_10 regs (by decide)))
    (fun u _ => read_x0 u)
  rw [observe4 _ _ _ r4_10] at h4
  let m5 := stored 4 base (p.physical (state.ctx+96#64)) (0#64) m4
  have l5 : Live p s base m5 5 := l4.stored_next b slot4 _ rfl
  have mem4 := stored_memory (p:=p) (t:=m4) 4 base (state.ctx+96#64) (0#64) mem3
  have r5_10 : m5.regs.get? .x10 = some (state.ctx) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10]
  have h5 := op5 b l5 r5_10
  let m6 := writeAdvanced base 5 m5 .x16 (state.ctx + 40#64)
  have l6 : Live p s base m6 6 := l5.written .x16 _ rfl rfl
  change Prefix p base stop state m5 [event base 5] m6 at h5
  have h6 := constant_prefix b l6.stable l6.image 6 l6.pc (.Regidx 17) .x17 (by decide) rfl 24 rfl put17
  rw [observe_quiet _ _ _ (by decide)] at h6
  let m7 := writeAdvanced base 6 m6 .x17 (24#64)
  have l7 : Live p s base m7 7 := l6.written .x17 _ rfl rfl
  change Prefix p base stop state m6 [event base 6] m7 at h6
  have h7 := constant_prefix b l7.stable l7.image 7 l7.pc (.Regidx 14) .x14 (by decide) rfl 0 rfl put14
  rw [observe_quiet _ _ _ (by decide)] at h7
  let m8 := writeAdvanced base 7 m7 .x14 (0#64)
  have l8 : Live p s base m8 8 := l7.written .x14 _ rfl rfl
  change Prefix p base stop state m7 [event base 7] m8 at h7
  have r8_2 : m8.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10]
  have r8_16 : m8.regs.get? .x16 = some (state.ctx + 40#64) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10]
  have r8_17 : m8.regs.get? .x17 = some (24#64) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10]
  have r8_14 : m8.regs.get? .x14 = some (0#64) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10]
  exact ⟨m8,h0.append (h1.append (h2.append (h3.append (h4.append (h5.append (h6.append (h7))))))),l8,r8_2,r8_16,r8_17,r8_14,mem4⟩

end Libp2p.ShellClose.RISCV64
