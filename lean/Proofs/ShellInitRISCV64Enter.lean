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

theorem doEnter (b : Boundary p s base state stop) (live : Live p s base t 0)
    (in1 : t.regs.get? .x1 = some (stop))
    (in2 : t.regs.get? .x2 = some (state.sp))
    (in10 : t.regs.get? .x10 = some (state.input))
    (in11 : t.regs.get? .x11 = some (state.ctx))
    : ∃ u, Prefix p base stop state t (enterTrace base state) u ∧
      Stable p s u ∧ u.regs.get? .PC = some (layoutBase base) ∧
      u.regs.get? .x1 = some (resume base) ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x10 = some (state.input) ∧
      u.regs.get? .x11 = some (state.frame) ∧
      u.mem = (store p (store p t (state.frame+56#64) (stop)) (state.frame+48#64) (state.ctx)).mem := by
  let m0 := t
  have l0 : Live p s base m0 0 := live
  have r0_2 : m0.regs.get? .x2 = some (state.sp) := by
    simp (disch := decide) only [m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in1,in2,in10,in11]
  have h0 := op0 b l0 r0_2
  have delta : state.sp + 18446744073709551552#64 = state.frame := by rw [Args.frame,BitVec.sub_eq_add_neg];rfl
  rw [delta] at h0
  let m1 := writeAdvanced base 0 m0 .x2 (state.frame)
  have l1 : Live p s base m1 1 := l0.written .x2 _ rfl rfl
  change Prefix p base stop state m0 [event base 0] m1 at h0
  have r1_2 : m1.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in1,in2,in10,in11]
  have r1_1 : m1.regs.get? .x1 = some (stop) := by
    simp (disch := decide) only [m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in1,in2,in10,in11]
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
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in1,in2,in10,in11]
  have r2_11 : m2.regs.get? .x11 = some (state.ctx) := by
    simp (disch := decide) only [m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in1,in2,in10,in11]
  have slot2 : Slot state (state.frame+48#64) := (scratch b 48 (by decide) (by decide))
  have h2 := store_prefix b slot2 2 l2 (word := state.ctx) (ptr := state.frame)
    (.Regidx 11) (.Regidx 2) 48 rfl rfl
    (fun u regs => reg2 u _ (prep_read r2_2 regs (by decide)))
    (fun u regs => reg11 u _ (prep_read r2_11 regs (by decide)))
  rw [observe2 _ _ _ r2_2] at h2
  let m3 := stored 2 base (p.physical (state.frame+48#64)) (state.ctx) m2
  have l3 : Live p s base m3 3 := l2.stored_next b slot2 _ rfl
  have mem2 := stored_memory (p:=p) (t:=m2) 2 base (state.frame+48#64) (state.ctx) mem1
  have r3_2 : m3.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in1,in2,in10,in11]
  have h3 := op3 b l3 r3_2
  rw [BitVec.add_zero] at h3
  let m4 := writeAdvanced base 3 m3 .x11 (state.frame)
  have l4 : Live p s base m4 4 := l3.written .x11 _ rfl rfl
  change Prefix p base stop state m3 [event base 3] m4 at h3
  have h4 := callStep b l4
  let m5 := invoked base m4
  have l5 : Stable p s m5 :=
    (((l4.stable.put .nextPC _ rfl).put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl
  have r5_1 : m5.regs.get? .x1 = some (resume base) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in1,in2,in10,in11]
  have r5_2 : m5.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in1,in2,in10,in11]
  have r5_10 : m5.regs.get? .x10 = some (state.input) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in1,in2,in10,in11]
  have r5_11 : m5.regs.get? .x11 = some (state.frame) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in1,in2,in10,in11]
  exact ⟨m5,h0.append (h1.append (h2.append (h3.append (h4)))),l5,read_put _ _ _,r5_1,r5_2,r5_10,r5_11,mem2⟩

end Libp2p.ShellInit.RISCV64
