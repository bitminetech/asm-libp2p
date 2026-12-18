import Proofs.ShellFlushRISCV64Memory
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doSend (b : Boundary p s base state stop) (live : Live p s base t 21)
    {sent : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in20 : t.regs.get? .x20 = some (word state.used))
    (in19 : t.regs.get? .x19 = some (sent))
    (in21 : t.regs.get? .x21 = some (0#64))
    (val21 : mappedBytes (p.view t) state.ctx 8 = state.lease.socket)
    : ∃ u, Prefix p base stop state t ([event base 21 (some (state.ctx,8)),event base 22,event base 23,event base 24,event base 25,event base 26,event base 27,event base 28,event base 29]) u ∧
      Live p s base u 30 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x20 = some (word state.used) ∧
      u.regs.get? .x19 = some (sent) ∧
      u.regs.get? .x21 = some (0#64) ∧
      u.regs.get? .x10 = some (state.lease.socket) ∧
      u.regs.get? .x11 = some (((state.ctx + 32#64) + sent)) ∧
      u.regs.get? .x12 = some ((word state.used - sent)) ∧
      u.regs.get? .x13 = some ((16384#64 + 64#64)) ∧
      u.regs.get? .x14 = some (0#64) ∧
      u.regs.get? .x15 = some (0#64) ∧
      u.regs.get? .x17 = some (206#64) ∧
      u.mem = t.mem := by
  let m21 := t
  have l21 : Live p s base m21 21 := live
  have r21_9 : m21.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have h21 := field_prefix b l21.stable l21.image 21 l21.pc
    (ptr := state.ctx) (address := state.ctx) (.Regidx 10) (.Regidx 9) 0 rfl (BitVec.add_zero _)
    (loan := (.wordAt (show Slot state state.ctx from by simpa [word] using (entrySlot b 0 (by decide) (by decide))))) (show Slot state state.ctx from by simpa [word] using (entrySlot b 0 (by decide) (by decide))).aligned
    (fun u regs => reg9 u _ (prep_read r21_9 regs (by decide))) .x10 rfl (by decide) put10
  have v21 : mappedBytes (p.view m21) state.ctx 8 = state.lease.socket := val21
  rw [v21, observe21 _ _ _ r21_9] at h21
  let m22 := writeAdvanced base 21 m21 .x10 (state.lease.socket)
  have l22 : Live p s base m22 22 := l21.written .x10 _ rfl rfl
  change Prefix p base stop state m21 [event base 21 (some (state.ctx,8))] m22 at h21
  have r22_9 : m22.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have h22 := op22 b l22 r22_9
  let m23 := writeAdvanced base 22 m22 .x11 ((state.ctx + 32#64))
  have l23 : Live p s base m23 23 := l22.written .x11 _ rfl rfl
  change Prefix p base stop state m22 [event base 22] m23 at h22
  have r23_11 : m23.regs.get? .x11 = some ((state.ctx + 32#64)) := by
    simp (disch := decide) only [m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r23_19 : m23.regs.get? .x19 = some (sent) := by
    simp (disch := decide) only [m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have h23 := op23 b l23 r23_11 r23_19
  let m24 := writeAdvanced base 23 m23 .x11 (((state.ctx + 32#64) + sent))
  have l24 : Live p s base m24 24 := l23.written .x11 _ rfl rfl
  change Prefix p base stop state m23 [event base 23] m24 at h23
  have r24_20 : m24.regs.get? .x20 = some (word state.used) := by
    simp (disch := decide) only [m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r24_19 : m24.regs.get? .x19 = some (sent) := by
    simp (disch := decide) only [m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have h24 := op24 b l24 r24_20 r24_19
  let m25 := writeAdvanced base 24 m24 .x12 ((word state.used - sent))
  have l25 : Live p s base m25 25 := l24.written .x12 _ rfl rfl
  change Prefix p base stop state m24 [event base 24] m25 at h24
  have h25 := op25 b l25
  let m26 := writeAdvanced base 25 m25 .x13 (16384#64)
  have l26 : Live p s base m26 26 := l25.written .x13 _ rfl rfl
  change Prefix p base stop state m25 [event base 25] m26 at h25
  have r26_13 : m26.regs.get? .x13 = some (16384#64) := by
    simp (disch := decide) only [m26,m25,m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have h26 := op26 b l26 r26_13
  let m27 := writeAdvanced base 26 m26 .x13 ((16384#64 + 64#64))
  have l27 : Live p s base m27 27 := l26.written .x13 _ rfl rfl
  change Prefix p base stop state m26 [event base 26] m27 at h26
  have h27 := op27 b l27
  let m28 := writeAdvanced base 27 m27 .x14 (0#64)
  have l28 : Live p s base m28 28 := l27.written .x14 _ rfl rfl
  change Prefix p base stop state m27 [event base 27] m28 at h27
  have h28 := op28 b l28
  let m29 := writeAdvanced base 28 m28 .x15 (0#64)
  have l29 : Live p s base m29 29 := l28.written .x15 _ rfl rfl
  change Prefix p base stop state m28 [event base 28] m29 at h28
  have h29 := op29 b l29
  let m30 := writeAdvanced base 29 m29 .x17 (206#64)
  have l30 : Live p s base m30 30 := l29.written .x17 _ rfl rfl
  change Prefix p base stop state m29 [event base 29] m30 at h29
  have r30_2 : m30.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r30_9 : m30.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r30_18 : m30.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r30_20 : m30.regs.get? .x20 = some (word state.used) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r30_19 : m30.regs.get? .x19 = some (sent) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r30_21 : m30.regs.get? .x21 = some (0#64) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r30_10 : m30.regs.get? .x10 = some (state.lease.socket) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r30_11 : m30.regs.get? .x11 = some (((state.ctx + 32#64) + sent)) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r30_12 : m30.regs.get? .x12 = some ((word state.used - sent)) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r30_13 : m30.regs.get? .x13 = some ((16384#64 + 64#64)) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r30_14 : m30.regs.get? .x14 = some (0#64) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r30_15 : m30.regs.get? .x15 = some (0#64) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r30_17 : m30.regs.get? .x17 = some (206#64) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  exact ⟨m30,h21.append (h22.append (h23.append (h24.append (h25.append (h26.append (h27.append (h28.append (h29)))))))),l30,r30_2,r30_9,r30_18,r30_20,r30_19,r30_21,r30_10,r30_11,r30_12,r30_13,r30_14,r30_15,r30_17,rfl⟩

end Libp2p.ShellFlush.RISCV64
