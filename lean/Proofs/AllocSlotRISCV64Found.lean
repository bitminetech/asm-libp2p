import Proofs.AllocSlotRISCV64Clear

namespace Libp2p.AllocSlot.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 9500000

structure Found (q : Request) (t : Machine) (query out off h : Address) : Prop where
  output : t.regs.get? .x12 = some out
  offset : t.regs.get? .x13 = some off
  size : t.regs.get? .x15 = some (BitVec.ofNat 64 (stride q))
  ptr : t.regs.get? .x16 = some (query + off)
  head : t.regs.get? .x17 = some h

theorem initRow {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q)
    {off h : Address} (live : Live p s base t 11)
    (inv : Found q t query out off h) (same : t.mem = s.mem) (inside : InTable q off)
    (active : h >>> 32 = 0#64) :
    ∃ final, ClosedExecution base stop (PeerSafe p base state query out stop q) t (foundTrace base (query+off) out q.payload) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (allocate (store p) query out q s off h).mem := by
  have h11 := op11 b live inv.head
  let m12 := writeAdvanced base 11 t .x17 (h+1#64)
  have l12 : Live p s base m12 12 := live.written .x17 _ rfl rfl
  have h12 := constant_prefix b l12.stable l12.image 12 l12.pc (.Regidx 5) .x5
    (by decide) rfl 1 rfl put5
  rw [observe_quiet _ _ _ (by decide)] at h12
  let m13 := writeAdvanced base 12 m12 .x5 1#64
  have l13 : Live p s base m13 13 := l12.written .x5 _ rfl rfl
  have h13 := op13 b l13 (x := 1#64) (by simp (disch := decide) only [m13,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,stored,patch_regs,read_put_other,read_put])
  let m14 := writeAdvanced base 13 m13 .x5 0x100000000#64
  have l14 : Live p s base m14 14 := l13.written .x5 _ rfl rfl
  have h14 := op14 b l14 (x := h+1#64) (y := 0x100000000#64)
    (by simp (disch := decide) only [m14,m13,m12,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,stored,patch_regs,read_put_other,read_put]) (by simp (disch := decide) only [m14,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,stored,patch_regs,read_put_other,read_put])
  rw [packed active] at h14
  let m15 := writeAdvanced base 14 m14 .x17 (nextHeader h)
  have l15 : Live p s base m15 15 := l14.written .x17 _ rfl rfl
  have ptr : m15.regs.get? .x16 = some (query + off) := by simp (disch := decide) only [m15,m14,m13,m12,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,stored,patch_regs,read_put_other,read_put,inv.ptr]
  have value : m15.regs.get? .x17 = some (nextHeader h) := by simp (disch := decide) only [m15,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,stored,patch_regs,read_put_other,read_put]
  have w : Writable q query out (query+off) := start inside
  have h15 := store_prefix b w 15 l15 (ptr := query+off) (word := nextHeader h)
    (.Regidx 17) (.Regidx 16) 0 rfl (BitVec.add_zero _)
    (fun u regs => reg16 u _ (prep_read ptr regs (by decide)))
    (fun u regs => reg17 u _ (prep_read value regs (by decide)))
  rw [observe15 _ _ _ ptr] at h15
  let m16 := stored 15 base (p.physical (query+off)) (nextHeader h) m15
  have l16 : Live p s base m16 16 := l15.stored_next b w _ rfl
  have after : Cursor m16 out off (query+off) q.payload := by
    constructor <;> simp (disch := decide) only [m16,m15,m14,m13,m12,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,stored,patch_regs,read_put_other,read_put,inv.output,inv.offset,inv.ptr,inv.size,bytes,stride]
  obtain ⟨f,run,stable,status,mem⟩ := clearPayload b l16 after
    (stored_memory (p := p) 15 base (query+off) (nextHeader h) (show m15.mem = s.mem from same))
    inside (idx := 0) (by simp [bytes]) (Nat.zero_add _)
  exact ⟨f,(h11 _ _ (h12 _ _ (h13 _ _ (h14 _ _ (h15 _ _ run))))),stable,status,mem⟩

end Libp2p.AllocSlot.RISCV64
