import Proofs.ShellListenRISCV64Memory
namespace Libp2p.ShellListen.RISCV64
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
    (in11 : t.regs.get? .x11 = some (state.input))
    (in12 : t.regs.get? .x12 = some (state.result))
    (in9 : t.regs.get? .x9 = some (state.saved .x9))
    (in18 : t.regs.get? .x18 = some (state.saved .x18))
    (in19 : t.regs.get? .x19 = some (state.saved .x19))
    (in20 : t.regs.get? .x20 = some (state.saved .x20))
    (in21 : t.regs.get? .x21 = some (state.saved .x21))
    (in22 : t.regs.get? .x22 = some (state.saved .x22))
    : ∃ u, Prefix p base stop state t ([event base 0,event base 1 (some (state.frame,8)),event base 2 (some ((state.frame+8#64),8)),event base 3 (some ((state.frame+16#64),8)),event base 4 (some ((state.frame+24#64),8)),event base 5 (some ((state.frame+32#64),8)),event base 6 (some ((state.frame+40#64),8)),event base 7 (some ((state.frame+48#64),8)),event base 8,event base 9,event base 10]) u ∧
      Live p s base u 11 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.input) ∧
      u.regs.get? .x19 = some (state.result) ∧
      u.mem = (store p (store p (store p (store p (store p (store p (store p t state.frame (stop)) (state.frame+8#64) (state.saved .x9)) (state.frame+16#64) (state.saved .x18)) (state.frame+24#64) (state.saved .x19)) (state.frame+32#64) (state.saved .x20)) (state.frame+40#64) (state.saved .x21)) (state.frame+48#64) (state.saved .x22)).mem := by
  let m0 := t
  have l0 : Live p s base m0 0 := live
  have r0_2 : m0.regs.get? .x2 = some (state.sp) := by
    simp (disch := decide) only [m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10,in11,in12,in9,in18,in19,in20,in21,in22]
  have h0 := op0 b l0 r0_2
  have delta : state.sp + 18446744073709551408#64 = state.frame := by rw [Args.frame,BitVec.sub_eq_add_neg];rfl
  rw [delta] at h0
  let m1 := writeAdvanced base 0 m0 .x2 (state.frame)
  have l1 : Live p s base m1 1 := l0.written .x2 _ rfl rfl
  change Prefix p base stop state m0 [event base 0] m1 at h0
  have r1_2 : m1.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10,in11,in12,in9,in18,in19,in20,in21,in22]
  have r1_1 : m1.regs.get? .x1 = some (stop) := by
    simp (disch := decide) only [m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10,in11,in12,in9,in18,in19,in20,in21,in22]
  have slot1 : Slot state state.frame := (by simpa [word] using scratch b 0 (by decide) (by decide))
  have h1 := store_prefix b slot1 1 l1 (word := stop) (ptr := state.frame)
    (.Regidx 1) (.Regidx 2) 0 rfl (BitVec.add_zero _)
    (fun u regs => reg2 u _ (prep_read r1_2 regs (by decide)))
    (fun u regs => reg1 u _ (prep_read r1_1 regs (by decide)))
  rw [observe1 _ _ _ r1_2] at h1
  let m2 := stored 1 base (p.physical state.frame) (stop) m1
  have l2 : Live p s base m2 2 := l1.stored_next b slot1 _ rfl
  have mem1 := stored_memory (p:=p) (t:=m1) 1 base state.frame (stop) (show m1.mem = t.mem from rfl)
  change Prefix p base stop state m1 [event base 1 (some (state.frame,8))] m2 at h1
  have r2_2 : m2.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10,in11,in12,in9,in18,in19,in20,in21,in22]
  have r2_9 : m2.regs.get? .x9 = some (state.saved .x9) := by
    simp (disch := decide) only [m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10,in11,in12,in9,in18,in19,in20,in21,in22]
  have slot2 : Slot state (state.frame+8#64) := (scratch b 8 (by decide) (by decide))
  have h2 := store_prefix b slot2 2 l2 (word := state.saved .x9) (ptr := state.frame)
    (.Regidx 9) (.Regidx 2) 8 rfl rfl
    (fun u regs => reg2 u _ (prep_read r2_2 regs (by decide)))
    (fun u regs => reg9 u _ (prep_read r2_9 regs (by decide)))
  rw [observe2 _ _ _ r2_2] at h2
  let m3 := stored 2 base (p.physical (state.frame+8#64)) (state.saved .x9) m2
  have l3 : Live p s base m3 3 := l2.stored_next b slot2 _ rfl
  have mem2 := stored_memory (p:=p) (t:=m2) 2 base (state.frame+8#64) (state.saved .x9) mem1
  have r3_2 : m3.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10,in11,in12,in9,in18,in19,in20,in21,in22]
  have r3_18 : m3.regs.get? .x18 = some (state.saved .x18) := by
    simp (disch := decide) only [m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10,in11,in12,in9,in18,in19,in20,in21,in22]
  have slot3 : Slot state (state.frame+16#64) := (scratch b 16 (by decide) (by decide))
  have h3 := store_prefix b slot3 3 l3 (word := state.saved .x18) (ptr := state.frame)
    (.Regidx 18) (.Regidx 2) 16 rfl rfl
    (fun u regs => reg2 u _ (prep_read r3_2 regs (by decide)))
    (fun u regs => reg18 u _ (prep_read r3_18 regs (by decide)))
  rw [observe3 _ _ _ r3_2] at h3
  let m4 := stored 3 base (p.physical (state.frame+16#64)) (state.saved .x18) m3
  have l4 : Live p s base m4 4 := l3.stored_next b slot3 _ rfl
  have mem3 := stored_memory (p:=p) (t:=m3) 3 base (state.frame+16#64) (state.saved .x18) mem2
  have r4_2 : m4.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10,in11,in12,in9,in18,in19,in20,in21,in22]
  have r4_19 : m4.regs.get? .x19 = some (state.saved .x19) := by
    simp (disch := decide) only [m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10,in11,in12,in9,in18,in19,in20,in21,in22]
  have slot4 : Slot state (state.frame+24#64) := (scratch b 24 (by decide) (by decide))
  have h4 := store_prefix b slot4 4 l4 (word := state.saved .x19) (ptr := state.frame)
    (.Regidx 19) (.Regidx 2) 24 rfl rfl
    (fun u regs => reg2 u _ (prep_read r4_2 regs (by decide)))
    (fun u regs => reg19 u _ (prep_read r4_19 regs (by decide)))
  rw [observe4 _ _ _ r4_2] at h4
  let m5 := stored 4 base (p.physical (state.frame+24#64)) (state.saved .x19) m4
  have l5 : Live p s base m5 5 := l4.stored_next b slot4 _ rfl
  have mem4 := stored_memory (p:=p) (t:=m4) 4 base (state.frame+24#64) (state.saved .x19) mem3
  have r5_2 : m5.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10,in11,in12,in9,in18,in19,in20,in21,in22]
  have r5_20 : m5.regs.get? .x20 = some (state.saved .x20) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10,in11,in12,in9,in18,in19,in20,in21,in22]
  have slot5 : Slot state (state.frame+32#64) := (scratch b 32 (by decide) (by decide))
  have h5 := store_prefix b slot5 5 l5 (word := state.saved .x20) (ptr := state.frame)
    (.Regidx 20) (.Regidx 2) 32 rfl rfl
    (fun u regs => reg2 u _ (prep_read r5_2 regs (by decide)))
    (fun u regs => reg20 u _ (prep_read r5_20 regs (by decide)))
  rw [observe5 _ _ _ r5_2] at h5
  let m6 := stored 5 base (p.physical (state.frame+32#64)) (state.saved .x20) m5
  have l6 : Live p s base m6 6 := l5.stored_next b slot5 _ rfl
  have mem5 := stored_memory (p:=p) (t:=m5) 5 base (state.frame+32#64) (state.saved .x20) mem4
  have r6_2 : m6.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10,in11,in12,in9,in18,in19,in20,in21,in22]
  have r6_21 : m6.regs.get? .x21 = some (state.saved .x21) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10,in11,in12,in9,in18,in19,in20,in21,in22]
  have slot6 : Slot state (state.frame+40#64) := (scratch b 40 (by decide) (by decide))
  have h6 := store_prefix b slot6 6 l6 (word := state.saved .x21) (ptr := state.frame)
    (.Regidx 21) (.Regidx 2) 40 rfl rfl
    (fun u regs => reg2 u _ (prep_read r6_2 regs (by decide)))
    (fun u regs => reg21 u _ (prep_read r6_21 regs (by decide)))
  rw [observe6 _ _ _ r6_2] at h6
  let m7 := stored 6 base (p.physical (state.frame+40#64)) (state.saved .x21) m6
  have l7 : Live p s base m7 7 := l6.stored_next b slot6 _ rfl
  have mem6 := stored_memory (p:=p) (t:=m6) 6 base (state.frame+40#64) (state.saved .x21) mem5
  have r7_2 : m7.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10,in11,in12,in9,in18,in19,in20,in21,in22]
  have r7_22 : m7.regs.get? .x22 = some (state.saved .x22) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10,in11,in12,in9,in18,in19,in20,in21,in22]
  have slot7 : Slot state (state.frame+48#64) := (scratch b 48 (by decide) (by decide))
  have h7 := store_prefix b slot7 7 l7 (word := state.saved .x22) (ptr := state.frame)
    (.Regidx 22) (.Regidx 2) 48 rfl rfl
    (fun u regs => reg2 u _ (prep_read r7_2 regs (by decide)))
    (fun u regs => reg22 u _ (prep_read r7_22 regs (by decide)))
  rw [observe7 _ _ _ r7_2] at h7
  let m8 := stored 7 base (p.physical (state.frame+48#64)) (state.saved .x22) m7
  have l8 : Live p s base m8 8 := l7.stored_next b slot7 _ rfl
  have mem7 := stored_memory (p:=p) (t:=m7) 7 base (state.frame+48#64) (state.saved .x22) mem6
  have r8_10 : m8.regs.get? .x10 = some (state.ctx) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10,in11,in12,in9,in18,in19,in20,in21,in22]
  have h8 := op8 b l8 r8_10
  rw [BitVec.zero_add] at h8
  let m9 := writeAdvanced base 8 m8 .x9 (state.ctx)
  have l9 : Live p s base m9 9 := l8.written .x9 _ rfl rfl
  change Prefix p base stop state m8 [event base 8] m9 at h8
  have r9_11 : m9.regs.get? .x11 = some (state.input) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10,in11,in12,in9,in18,in19,in20,in21,in22]
  have h9 := op9 b l9 r9_11
  rw [BitVec.zero_add] at h9
  let m10 := writeAdvanced base 9 m9 .x18 (state.input)
  have l10 : Live p s base m10 10 := l9.written .x18 _ rfl rfl
  change Prefix p base stop state m9 [event base 9] m10 at h9
  have r10_12 : m10.regs.get? .x12 = some (state.result) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10,in11,in12,in9,in18,in19,in20,in21,in22]
  have h10 := op10 b l10 r10_12
  rw [BitVec.zero_add] at h10
  let m11 := writeAdvanced base 10 m10 .x19 (state.result)
  have l11 : Live p s base m11 11 := l10.written .x19 _ rfl rfl
  change Prefix p base stop state m10 [event base 10] m11 at h10
  have r11_2 : m11.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10,in11,in12,in9,in18,in19,in20,in21,in22]
  have r11_9 : m11.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10,in11,in12,in9,in18,in19,in20,in21,in22]
  have r11_18 : m11.regs.get? .x18 = some (state.input) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10,in11,in12,in9,in18,in19,in20,in21,in22]
  have r11_19 : m11.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in1,in2,in10,in11,in12,in9,in18,in19,in20,in21,in22]
  exact ⟨m11,h0.append (h1.append (h2.append (h3.append (h4.append (h5.append (h6.append (h7.append (h8.append (h9.append (h10)))))))))),l11,r11_2,r11_9,r11_18,r11_19,mem7⟩

end Libp2p.ShellListen.RISCV64
