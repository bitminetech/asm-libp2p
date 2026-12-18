import Proofs.ShellUdpReadRISCV64Memory
namespace Libp2p.ShellUdpRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doRoom (b : Boundary p s base state stop) (live : Live p s base t 15)
    {q : Request}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in19 : t.regs.get? .x19 = some (word state.request.index))
    (in20 : t.regs.get? .x20 = some (state.request.socket))
    (val15 : mappedBytes (p.view t) state.events 8 = word q.extent)
    (val16 : mappedBytes (p.view t) (state.events+8#64) 8 = word q.offset)
    (val17 : mappedBytes (p.view t) (state.events+16#64) 8 = word q.count)
    : ∃ u, Prefix p base stop state t ([event base 15 (some (state.events,8)),event base 16 (some ((state.events+8#64),8)),event base 17 (some ((state.events+16#64),8)),event base 18,event base 19,event base 20,event base 21]) u ∧
      Live p s base u 22 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x19 = some (word state.request.index) ∧
      u.regs.get? .x20 = some (state.request.socket) ∧
      u.regs.get? .x5 = some (((word q.extent - word q.offset) - word q.count)) ∧
      u.regs.get? .x6 = some (word q.offset) ∧
      u.regs.get? .x7 = some (word q.count) ∧
      u.regs.get? .x28 = some ((4096#64 + 18446744073709549632#64)) ∧
      u.mem = t.mem := by
  let m15 := t
  have l15 : Live p s base m15 15 := live
  have r15_18 : m15.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m15,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20]
  have h15 := field_prefix b l15.stable l15.image 15 l15.pc
    (ptr := state.events) (address := state.events) (.Regidx 5) (.Regidx 18) 0 rfl (BitVec.add_zero _)
    (loan := (.wordAt (show Slot state state.events from by simpa [word] using (listSlot b 0 (by decide) (by decide))))) (show Slot state state.events from by simpa [word] using (listSlot b 0 (by decide) (by decide))).aligned
    (fun u regs => reg18 u _ (prep_read r15_18 regs (by decide))) .x5 rfl (by decide) put5
  have v15 : mappedBytes (p.view m15) state.events 8 = word q.extent := val15
  rw [v15, observe15 _ _ _ r15_18] at h15
  let m16 := writeAdvanced base 15 m15 .x5 (word q.extent)
  have l16 : Live p s base m16 16 := l15.written .x5 _ rfl rfl
  change Prefix p base stop state m15 [event base 15 (some (state.events,8))] m16 at h15
  have r16_18 : m16.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m16,m15,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20]
  have h16 := field_prefix b l16.stable l16.image 16 l16.pc
    (ptr := state.events) (address := (state.events+8#64)) (.Regidx 6) (.Regidx 18) 8 rfl rfl
    (loan := (.wordAt (listSlot b 8 (by decide) (by decide)))) (listSlot b 8 (by decide) (by decide)).aligned
    (fun u regs => reg18 u _ (prep_read r16_18 regs (by decide))) .x6 rfl (by decide) put6
  have v16 : mappedBytes (p.view m16) (state.events+8#64) 8 = word q.offset := val16
  rw [v16, observe16 _ _ _ r16_18] at h16
  let m17 := writeAdvanced base 16 m16 .x6 (word q.offset)
  have l17 : Live p s base m17 17 := l16.written .x6 _ rfl rfl
  change Prefix p base stop state m16 [event base 16 (some ((state.events+8#64),8))] m17 at h16
  have r17_18 : m17.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m17,m16,m15,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20]
  have h17 := field_prefix b l17.stable l17.image 17 l17.pc
    (ptr := state.events) (address := (state.events+16#64)) (.Regidx 7) (.Regidx 18) 16 rfl rfl
    (loan := (.wordAt (listSlot b 16 (by decide) (by decide)))) (listSlot b 16 (by decide) (by decide)).aligned
    (fun u regs => reg18 u _ (prep_read r17_18 regs (by decide))) .x7 rfl (by decide) put7
  have v17 : mappedBytes (p.view m17) (state.events+16#64) 8 = word q.count := val17
  rw [v17, observe17 _ _ _ r17_18] at h17
  let m18 := writeAdvanced base 17 m17 .x7 (word q.count)
  have l18 : Live p s base m18 18 := l17.written .x7 _ rfl rfl
  change Prefix p base stop state m17 [event base 17 (some ((state.events+16#64),8))] m18 at h17
  have r18_5 : m18.regs.get? .x5 = some (word q.extent) := by
    simp (disch := decide) only [m18,m17,m16,m15,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20]
  have r18_6 : m18.regs.get? .x6 = some (word q.offset) := by
    simp (disch := decide) only [m18,m17,m16,m15,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20]
  have h18 := op18 b l18 r18_5 r18_6
  let m19 := writeAdvanced base 18 m18 .x5 ((word q.extent - word q.offset))
  have l19 : Live p s base m19 19 := l18.written .x5 _ rfl rfl
  change Prefix p base stop state m18 [event base 18] m19 at h18
  have r19_5 : m19.regs.get? .x5 = some ((word q.extent - word q.offset)) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20]
  have r19_7 : m19.regs.get? .x7 = some (word q.count) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20]
  have h19 := op19 b l19 r19_5 r19_7
  let m20 := writeAdvanced base 19 m19 .x5 (((word q.extent - word q.offset) - word q.count))
  have l20 : Live p s base m20 20 := l19.written .x5 _ rfl rfl
  change Prefix p base stop state m19 [event base 19] m20 at h19
  have h20 := op20 b l20
  let m21 := writeAdvanced base 20 m20 .x28 (4096#64)
  have l21 : Live p s base m21 21 := l20.written .x28 _ rfl rfl
  change Prefix p base stop state m20 [event base 20] m21 at h20
  have r21_28 : m21.regs.get? .x28 = some (4096#64) := by
    simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20]
  have h21 := op21 b l21 r21_28
  let m22 := writeAdvanced base 21 m21 .x28 ((4096#64 + 18446744073709549632#64))
  have l22 : Live p s base m22 22 := l21.written .x28 _ rfl rfl
  change Prefix p base stop state m21 [event base 21] m22 at h21
  have r22_2 : m22.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,m15,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20]
  have r22_9 : m22.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,m15,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20]
  have r22_18 : m22.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,m15,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20]
  have r22_19 : m22.regs.get? .x19 = some (word state.request.index) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,m15,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20]
  have r22_20 : m22.regs.get? .x20 = some (state.request.socket) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,m15,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20]
  have r22_5 : m22.regs.get? .x5 = some (((word q.extent - word q.offset) - word q.count)) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,m15,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20]
  have r22_6 : m22.regs.get? .x6 = some (word q.offset) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,m15,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20]
  have r22_7 : m22.regs.get? .x7 = some (word q.count) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,m15,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20]
  have r22_28 : m22.regs.get? .x28 = some ((4096#64 + 18446744073709549632#64)) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,m15,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20]
  exact ⟨m22,h15.append (h16.append (h17.append (h18.append (h19.append (h20.append (h21)))))),l22,r22_2,r22_9,r22_18,r22_19,r22_20,r22_5,r22_6,r22_7,r22_28,rfl⟩

end Libp2p.ShellUdpRead.RISCV64
