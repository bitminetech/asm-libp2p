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

theorem doFixed (b : Boundary p s base state stop) (live : Live p s base t 18)
    {q : Params}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in11 : t.regs.get? .x11 = some (state.ctx))
    (in15 : t.regs.get? .x15 = some (noneSocket))
    (val18 : mappedBytes (p.view t) (state.frame+8#64) 8 = q.capacity)
    (val19 : mappedBytes (p.view t) (state.frame+16#64) 8 = rounded q)
    (val20 : mappedBytes (p.view t) (state.frame+24#64) 8 = stride q)
    (val21 : mappedBytes (p.view t) (state.frame+32#64) 8 = pollOffset)
    (val22 : mappedBytes (p.view t) (state.frame+40#64) 8 = entriesOffset q)
    (cap : 264 ≤ state.size.toNat)
    : ∃ u, Prefix p base stop state t (fixedTrace base state) u ∧
      Live p s base u 31 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x11 = some (state.ctx) ∧
      u.regs.get? .x14 = some (stride q) ∧
      u.regs.get? .x15 = some (noneSocket) ∧
      u.regs.get? .x16 = some (state.ctx + entriesOffset q) ∧
      u.regs.get? .x17 = some (q.capacity) ∧
      u.mem = (store p (store p (store p (store p (store p (store p (store p t (state.ctx+8#64) (q.capacity)) (state.ctx+16#64) (rounded q)) (state.ctx+24#64) (stride q)) (state.ctx+32#64) (0#64)) (state.ctx+80#64) (pollOffset)) (state.ctx+88#64) (entriesOffset q)) (state.ctx+96#64) (0#64)).mem := by
  let m18 := t
  have l18 : Live p s base m18 18 := live
  have r18_2 : m18.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15]
  have h18 := field_prefix b l18.stable l18.image 18 l18.pc
    (ptr := state.frame) (address := (state.frame+8#64)) (.Regidx 17) (.Regidx 2) 8 rfl rfl
    (loan := (.stack 8 (by decide) (by decide))) (scratch b 8 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r18_2 regs (by decide))) .x17 rfl (by decide) put17
  have v18 : mappedBytes (p.view m18) (state.frame+8#64) 8 = q.capacity := val18
  rw [v18, observe18 _ _ _ r18_2] at h18
  let m19 := writeAdvanced base 18 m18 .x17 (q.capacity)
  have l19 : Live p s base m19 19 := l18.written .x17 _ rfl rfl
  change Prefix p base stop state m18 [event base 18 (some ((state.frame+8#64),8))] m19 at h18
  have r19_2 : m19.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15]
  have h19 := field_prefix b l19.stable l19.image 19 l19.pc
    (ptr := state.frame) (address := (state.frame+16#64)) (.Regidx 12) (.Regidx 2) 16 rfl rfl
    (loan := (.stack 16 (by decide) (by decide))) (scratch b 16 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r19_2 regs (by decide))) .x12 rfl (by decide) put12
  have v19 : mappedBytes (p.view m19) (state.frame+16#64) 8 = rounded q := val19
  rw [v19, observe19 _ _ _ r19_2] at h19
  let m20 := writeAdvanced base 19 m19 .x12 (rounded q)
  have l20 : Live p s base m20 20 := l19.written .x12 _ rfl rfl
  change Prefix p base stop state m19 [event base 19 (some ((state.frame+16#64),8))] m20 at h19
  have r20_2 : m20.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15]
  have h20 := field_prefix b l20.stable l20.image 20 l20.pc
    (ptr := state.frame) (address := (state.frame+24#64)) (.Regidx 14) (.Regidx 2) 24 rfl rfl
    (loan := (.stack 24 (by decide) (by decide))) (scratch b 24 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r20_2 regs (by decide))) .x14 rfl (by decide) put14
  have v20 : mappedBytes (p.view m20) (state.frame+24#64) 8 = stride q := val20
  rw [v20, observe20 _ _ _ r20_2] at h20
  let m21 := writeAdvanced base 20 m20 .x14 (stride q)
  have l21 : Live p s base m21 21 := l20.written .x14 _ rfl rfl
  change Prefix p base stop state m20 [event base 20 (some ((state.frame+24#64),8))] m21 at h20
  have r21_2 : m21.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15]
  have h21 := field_prefix b l21.stable l21.image 21 l21.pc
    (ptr := state.frame) (address := (state.frame+32#64)) (.Regidx 13) (.Regidx 2) 32 rfl rfl
    (loan := (.stack 32 (by decide) (by decide))) (scratch b 32 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r21_2 regs (by decide))) .x13 rfl (by decide) put13
  have v21 : mappedBytes (p.view m21) (state.frame+32#64) 8 = pollOffset := val21
  rw [v21, observe21 _ _ _ r21_2] at h21
  let m22 := writeAdvanced base 21 m21 .x13 (pollOffset)
  have l22 : Live p s base m22 22 := l21.written .x13 _ rfl rfl
  change Prefix p base stop state m21 [event base 21 (some ((state.frame+32#64),8))] m22 at h21
  have r22_2 : m22.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15]
  have h22 := field_prefix b l22.stable l22.image 22 l22.pc
    (ptr := state.frame) (address := (state.frame+40#64)) (.Regidx 16) (.Regidx 2) 40 rfl rfl
    (loan := (.stack 40 (by decide) (by decide))) (scratch b 40 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r22_2 regs (by decide))) .x16 rfl (by decide) put16
  have v22 : mappedBytes (p.view m22) (state.frame+40#64) 8 = entriesOffset q := val22
  rw [v22, observe22 _ _ _ r22_2] at h22
  let m23 := writeAdvanced base 22 m22 .x16 (entriesOffset q)
  have l23 : Live p s base m23 23 := l22.written .x16 _ rfl rfl
  change Prefix p base stop state m22 [event base 22 (some ((state.frame+40#64),8))] m23 at h22
  have r23_11 : m23.regs.get? .x11 = some (state.ctx) := by
    simp (disch := decide) only [m23,m22,m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15]
  have r23_17 : m23.regs.get? .x17 = some (q.capacity) := by
    simp (disch := decide) only [m23,m22,m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15]
  have slot23 : Slot state (state.ctx+8#64) := (dataSlot b 8 (by omega) (by decide))
  have h23 := store_prefix b slot23 23 l23 (word := q.capacity) (ptr := state.ctx)
    (.Regidx 17) (.Regidx 11) 8 rfl rfl
    (fun u regs => reg11 u _ (prep_read r23_11 regs (by decide)))
    (fun u regs => reg17 u _ (prep_read r23_17 regs (by decide)))
  rw [observe23 _ _ _ r23_11] at h23
  let m24 := stored 23 base (p.physical (state.ctx+8#64)) (q.capacity) m23
  have l24 : Live p s base m24 24 := l23.stored_next b slot23 _ rfl
  have mem23 := stored_memory (p:=p) (t:=m23) 23 base (state.ctx+8#64) (q.capacity) (show m23.mem = t.mem from rfl)
  have r24_11 : m24.regs.get? .x11 = some (state.ctx) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15]
  have r24_12 : m24.regs.get? .x12 = some (rounded q) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15]
  have slot24 : Slot state (state.ctx+16#64) := (dataSlot b 16 (by omega) (by decide))
  have h24 := store_prefix b slot24 24 l24 (word := rounded q) (ptr := state.ctx)
    (.Regidx 12) (.Regidx 11) 16 rfl rfl
    (fun u regs => reg11 u _ (prep_read r24_11 regs (by decide)))
    (fun u regs => reg12 u _ (prep_read r24_12 regs (by decide)))
  rw [observe24 _ _ _ r24_11] at h24
  let m25 := stored 24 base (p.physical (state.ctx+16#64)) (rounded q) m24
  have l25 : Live p s base m25 25 := l24.stored_next b slot24 _ rfl
  have mem24 := stored_memory (p:=p) (t:=m24) 24 base (state.ctx+16#64) (rounded q) mem23
  have r25_11 : m25.regs.get? .x11 = some (state.ctx) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15]
  have r25_14 : m25.regs.get? .x14 = some (stride q) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15]
  have slot25 : Slot state (state.ctx+24#64) := (dataSlot b 24 (by omega) (by decide))
  have h25 := store_prefix b slot25 25 l25 (word := stride q) (ptr := state.ctx)
    (.Regidx 14) (.Regidx 11) 24 rfl rfl
    (fun u regs => reg11 u _ (prep_read r25_11 regs (by decide)))
    (fun u regs => reg14 u _ (prep_read r25_14 regs (by decide)))
  rw [observe25 _ _ _ r25_11] at h25
  let m26 := stored 25 base (p.physical (state.ctx+24#64)) (stride q) m25
  have l26 : Live p s base m26 26 := l25.stored_next b slot25 _ rfl
  have mem25 := stored_memory (p:=p) (t:=m25) 25 base (state.ctx+24#64) (stride q) mem24
  have r26_11 : m26.regs.get? .x11 = some (state.ctx) := by
    simp (disch := decide) only [m26,m25,m24,m23,m22,m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15]
  have slot26 : Slot state (state.ctx+32#64) := (dataSlot b 32 (by omega) (by decide))
  have h26 := store_prefix b slot26 26 l26 (word := 0#64) (ptr := state.ctx)
    (.Regidx 0) (.Regidx 11) 32 rfl rfl
    (fun u regs => reg11 u _ (prep_read r26_11 regs (by decide)))
    (fun u _ => read_x0 u)
  rw [observe26 _ _ _ r26_11] at h26
  let m27 := stored 26 base (p.physical (state.ctx+32#64)) (0#64) m26
  have l27 : Live p s base m27 27 := l26.stored_next b slot26 _ rfl
  have mem26 := stored_memory (p:=p) (t:=m26) 26 base (state.ctx+32#64) (0#64) mem25
  have r27_11 : m27.regs.get? .x11 = some (state.ctx) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15]
  have r27_13 : m27.regs.get? .x13 = some (pollOffset) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15]
  have slot27 : Slot state (state.ctx+80#64) := (dataSlot b 80 (by omega) (by decide))
  have h27 := store_prefix b slot27 27 l27 (word := pollOffset) (ptr := state.ctx)
    (.Regidx 13) (.Regidx 11) 80 rfl rfl
    (fun u regs => reg11 u _ (prep_read r27_11 regs (by decide)))
    (fun u regs => reg13 u _ (prep_read r27_13 regs (by decide)))
  rw [observe27 _ _ _ r27_11] at h27
  let m28 := stored 27 base (p.physical (state.ctx+80#64)) (pollOffset) m27
  have l28 : Live p s base m28 28 := l27.stored_next b slot27 _ rfl
  have mem27 := stored_memory (p:=p) (t:=m27) 27 base (state.ctx+80#64) (pollOffset) mem26
  have r28_11 : m28.regs.get? .x11 = some (state.ctx) := by
    simp (disch := decide) only [m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15]
  have r28_16 : m28.regs.get? .x16 = some (entriesOffset q) := by
    simp (disch := decide) only [m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15]
  have slot28 : Slot state (state.ctx+88#64) := (dataSlot b 88 (by omega) (by decide))
  have h28 := store_prefix b slot28 28 l28 (word := entriesOffset q) (ptr := state.ctx)
    (.Regidx 16) (.Regidx 11) 88 rfl rfl
    (fun u regs => reg11 u _ (prep_read r28_11 regs (by decide)))
    (fun u regs => reg16 u _ (prep_read r28_16 regs (by decide)))
  rw [observe28 _ _ _ r28_11] at h28
  let m29 := stored 28 base (p.physical (state.ctx+88#64)) (entriesOffset q) m28
  have l29 : Live p s base m29 29 := l28.stored_next b slot28 _ rfl
  have mem28 := stored_memory (p:=p) (t:=m28) 28 base (state.ctx+88#64) (entriesOffset q) mem27
  have r29_11 : m29.regs.get? .x11 = some (state.ctx) := by
    simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15]
  have slot29 : Slot state (state.ctx+96#64) := (dataSlot b 96 (by omega) (by decide))
  have h29 := store_prefix b slot29 29 l29 (word := 0#64) (ptr := state.ctx)
    (.Regidx 0) (.Regidx 11) 96 rfl rfl
    (fun u regs => reg11 u _ (prep_read r29_11 regs (by decide)))
    (fun u _ => read_x0 u)
  rw [observe29 _ _ _ r29_11] at h29
  let m30 := stored 29 base (p.physical (state.ctx+96#64)) (0#64) m29
  have l30 : Live p s base m30 30 := l29.stored_next b slot29 _ rfl
  have mem29 := stored_memory (p:=p) (t:=m29) 29 base (state.ctx+96#64) (0#64) mem28
  have r30_11 : m30.regs.get? .x11 = some (state.ctx) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15]
  have r30_16 : m30.regs.get? .x16 = some (entriesOffset q) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15]
  have h30 := op30 b l30 r30_11 r30_16
  let m31 := writeAdvanced base 30 m30 .x16 (state.ctx + entriesOffset q)
  have l31 : Live p s base m31 31 := l30.written .x16 _ rfl rfl
  change Prefix p base stop state m30 [event base 30] m31 at h30
  have r31_2 : m31.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15]
  have r31_11 : m31.regs.get? .x11 = some (state.ctx) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15]
  have r31_14 : m31.regs.get? .x14 = some (stride q) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15]
  have r31_15 : m31.regs.get? .x15 = some (noneSocket) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15]
  have r31_16 : m31.regs.get? .x16 = some (state.ctx + entriesOffset q) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15]
  have r31_17 : m31.regs.get? .x17 = some (q.capacity) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15]
  exact ⟨m31,h18.append (h19.append (h20.append (h21.append (h22.append (h23.append (h24.append (h25.append (h26.append (h27.append (h28.append (h29.append (h30)))))))))))),l31,r31_2,r31_11,r31_14,r31_15,r31_16,r31_17,mem29⟩

end Libp2p.ShellInit.RISCV64
