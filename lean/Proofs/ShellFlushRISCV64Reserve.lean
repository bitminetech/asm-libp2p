import Proofs.ShellFlushRISCV64Memory
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doReserve (b : Boundary p s base state stop) (live : Live p s base t 11)
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in20 : t.regs.get? .x20 = some (word state.used))
    (val11 : mappedBytes (p.view t) state.events 8 = word state.request.extent)
    (val12 : mappedBytes (p.view t) (state.events+8#64) 8 = word state.request.offset)
    (val13 : mappedBytes (p.view t) (state.events+16#64) 8 = word state.request.count)
    : ∃ u, Prefix p base stop state t ([event base 11 (some (state.events,8)),event base 12 (some ((state.events+8#64),8)),event base 13 (some ((state.events+16#64),8)),event base 14,event base 15,event base 16,event base 17]) u ∧
      Live p s base u 18 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x20 = some (word state.used) ∧
      u.regs.get? .x5 = some (((word state.request.extent - word state.request.offset) - word state.request.count)) ∧
      u.regs.get? .x6 = some (64#64) ∧
      u.regs.get? .x10 = some (1#64) ∧
      u.mem = t.mem := by
  let m11 := t
  have l11 : Live p s base m11 11 := live
  have r11_18 : m11.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m11,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20]
  have h11 := field_prefix b l11.stable l11.image 11 l11.pc
    (ptr := state.events) (address := state.events) (.Regidx 5) (.Regidx 18) 0 rfl (BitVec.add_zero _)
    (loan := (.wordAt (show Slot state state.events from by simpa [word] using (listSlot b 0 (by decide) (by decide))))) (show Slot state state.events from by simpa [word] using (listSlot b 0 (by decide) (by decide))).aligned
    (fun u regs => reg18 u _ (prep_read r11_18 regs (by decide))) .x5 rfl (by decide) put5
  have v11 : mappedBytes (p.view m11) state.events 8 = word state.request.extent := val11
  rw [v11, observe11 _ _ _ r11_18] at h11
  let m12 := writeAdvanced base 11 m11 .x5 (word state.request.extent)
  have l12 : Live p s base m12 12 := l11.written .x5 _ rfl rfl
  change Prefix p base stop state m11 [event base 11 (some (state.events,8))] m12 at h11
  have r12_18 : m12.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m12,m11,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20]
  have h12 := field_prefix b l12.stable l12.image 12 l12.pc
    (ptr := state.events) (address := (state.events+8#64)) (.Regidx 6) (.Regidx 18) 8 rfl rfl
    (loan := (.wordAt (listSlot b 8 (by decide) (by decide)))) (listSlot b 8 (by decide) (by decide)).aligned
    (fun u regs => reg18 u _ (prep_read r12_18 regs (by decide))) .x6 rfl (by decide) put6
  have v12 : mappedBytes (p.view m12) (state.events+8#64) 8 = word state.request.offset := val12
  rw [v12, observe12 _ _ _ r12_18] at h12
  let m13 := writeAdvanced base 12 m12 .x6 (word state.request.offset)
  have l13 : Live p s base m13 13 := l12.written .x6 _ rfl rfl
  change Prefix p base stop state m12 [event base 12 (some ((state.events+8#64),8))] m13 at h12
  have r13_18 : m13.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m13,m12,m11,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20]
  have h13 := field_prefix b l13.stable l13.image 13 l13.pc
    (ptr := state.events) (address := (state.events+16#64)) (.Regidx 7) (.Regidx 18) 16 rfl rfl
    (loan := (.wordAt (listSlot b 16 (by decide) (by decide)))) (listSlot b 16 (by decide) (by decide)).aligned
    (fun u regs => reg18 u _ (prep_read r13_18 regs (by decide))) .x7 rfl (by decide) put7
  have v13 : mappedBytes (p.view m13) (state.events+16#64) 8 = word state.request.count := val13
  rw [v13, observe13 _ _ _ r13_18] at h13
  let m14 := writeAdvanced base 13 m13 .x7 (word state.request.count)
  have l14 : Live p s base m14 14 := l13.written .x7 _ rfl rfl
  change Prefix p base stop state m13 [event base 13 (some ((state.events+16#64),8))] m14 at h13
  have r14_5 : m14.regs.get? .x5 = some (word state.request.extent) := by
    simp (disch := decide) only [m14,m13,m12,m11,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20]
  have r14_6 : m14.regs.get? .x6 = some (word state.request.offset) := by
    simp (disch := decide) only [m14,m13,m12,m11,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20]
  have h14 := op14 b l14 r14_5 r14_6
  let m15 := writeAdvanced base 14 m14 .x5 ((word state.request.extent - word state.request.offset))
  have l15 : Live p s base m15 15 := l14.written .x5 _ rfl rfl
  change Prefix p base stop state m14 [event base 14] m15 at h14
  have r15_5 : m15.regs.get? .x5 = some ((word state.request.extent - word state.request.offset)) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20]
  have r15_7 : m15.regs.get? .x7 = some (word state.request.count) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20]
  have h15 := op15 b l15 r15_5 r15_7
  let m16 := writeAdvanced base 15 m15 .x5 (((word state.request.extent - word state.request.offset) - word state.request.count))
  have l16 : Live p s base m16 16 := l15.written .x5 _ rfl rfl
  change Prefix p base stop state m15 [event base 15] m16 at h15
  have h16 := op16 b l16
  let m17 := writeAdvanced base 16 m16 .x10 (1#64)
  have l17 : Live p s base m17 17 := l16.written .x10 _ rfl rfl
  change Prefix p base stop state m16 [event base 16] m17 at h16
  have h17 := op17 b l17
  let m18 := writeAdvanced base 17 m17 .x6 (64#64)
  have l18 : Live p s base m18 18 := l17.written .x6 _ rfl rfl
  change Prefix p base stop state m17 [event base 17] m18 at h17
  have r18_2 : m18.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,m13,m12,m11,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20]
  have r18_9 : m18.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,m13,m12,m11,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20]
  have r18_18 : m18.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,m13,m12,m11,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20]
  have r18_20 : m18.regs.get? .x20 = some (word state.used) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,m13,m12,m11,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20]
  have r18_5 : m18.regs.get? .x5 = some (((word state.request.extent - word state.request.offset) - word state.request.count)) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,m13,m12,m11,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20]
  have r18_6 : m18.regs.get? .x6 = some (64#64) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,m13,m12,m11,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20]
  have r18_10 : m18.regs.get? .x10 = some (1#64) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,m13,m12,m11,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20]
  exact ⟨m18,h11.append (h12.append (h13.append (h14.append (h15.append (h16.append (h17)))))),l18,r18_2,r18_9,r18_18,r18_20,r18_5,r18_6,r18_10,rfl⟩

end Libp2p.ShellFlush.RISCV64
