import Proofs.ConnPendingRISCV64Setup
import Proofs.ShellAddressRISCV64Operands
namespace Libp2p.ConnPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

open Libp2p.ShellAddress.RISCV64 (aligned_at)


theorem inspectFlags {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {e : Entry} (b : Boundary p s base state query out stop q)
    (inv : Scanning s t state query out q) (pos : Live p s base t 10)
    (cur : t.regs.get? .x14 = some (BitVec.ofNat 64 e.index))
    (inside : e ∈ q.chain) (data : mappedBytes (p.view s) (record state q e + 24#64) 8 = e.flags) :
    ∃ u, Prefix p base stop state query out q t ((pieces base query).flags (record state q e)) u ∧
      Candidate s u state query out q e ∧
      u.regs.get? .x28 = some e.flags ∧
      (if e.control ≠ 0#64 then Live p s base u 32 else Live p s base u 17) := by
  let m10 := t
  have l10 : Live p s base m10 10 := pos
  have h10 := test10 b l10 cur inv.none
  rw [if_neg (present b.valid inside)] at h10
  let m11 := fallthrough base 10 m10
  have l11 : Live p s base m11 11 := l10.fallen rfl
  have left11 : m11.regs.get? .x14 = some (BitVec.ofNat 64 e.index) := by
    simp (disch := decide) only [m11,m10,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,cur]
  have right11 : m11.regs.get? .x17 = some (368#64) := by
    simp (disch := decide) only [m11,m10,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,cur]
  have h11 := op11 b l11 left11 right11
  let m12 := writeAdvanced base 11 m11 .x6 (BitVec.ofNat 64 e.index * 368#64)
  have l12 : Live p s base m12 12 := l11.written .x6 _ rfl rfl
  have left12 : m12.regs.get? .x6 = some (BitVec.ofNat 64 e.index * 368#64) := by
    simp (disch := decide) only [m12,m11,m10,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,cur]
  have right12 : m12.regs.get? .x13 = some (BitVec.ofNat 64 q.table) := by
    simp (disch := decide) only [m12,m11,m10,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,cur]
  have h12 := op12 b l12 left12 right12
  rw [location_eq_rev q e] at h12
  let m13 := writeAdvanced base 12 m12 .x6 (location q e)
  have l13 : Live p s base m13 13 := l12.written .x6 _ rfl rfl
  have left13 : m13.regs.get? .x10 = some (state) := by
    simp (disch := decide) only [m13,m12,m11,m10,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,cur]
  have right13 : m13.regs.get? .x6 = some (location q e) := by
    simp (disch := decide) only [m13,m12,m11,m10,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,cur]
  have h13 := op13 b l13 left13 right13
  let m14 := writeAdvanced base 13 m13 .x7 (record state q e)
  have l14 : Live p s base m14 14 := l13.written .x7 _ rfl rfl
  have ptr14 : m14.regs.get? .x7 = some (record state q e) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,cur]
  have h14 := field_prefix b l14.stable l14.image 14 l14.pc
    (ptr := record state q e) (address := record state q e + 24#64) (.Regidx 28) (.Regidx 7) 24 rfl rfl
    (loan := Borrowed.stream e inside 24 (by decide)) (recordAligned b inside 24 (by decide) (by decide))
    (fun u regs => reg7 u _ (prep_read ptr14 regs (by decide))) .x28 rfl (by decide) put28
  have value14 : mappedBytes (p.view m14) (record state q e + 24#64) 8 = e.flags := by
    have mem : m14.mem = s.mem := inv.mem
    simpa only [Placement.view,mem] using data
  rw [value14, observe14 _ _ _ ptr14] at h14
  let m15 := writeAdvanced base 14 m14 .x28 (e.flags)
  have l15 : Live p s base m15 15 := l14.written .x28 _ rfl rfl
  have left15 : m15.regs.get? .x28 = some (e.flags) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,cur]
  have h15 := op15 b l15 left15
  let m16 := writeAdvanced base 15 m15 .x29 (e.control)
  have l16 : Live p s base m16 16 := l15.written .x29 _ rfl rfl
  have testValue : m16.regs.get? .x29 = some (e.control) := by
    simp (disch := decide) only [m16,m15,m14,m13,m12,m11,m10,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,cur]
  have h16 := test16 b l16 testValue
  have pre := h10.append (h11.append (h12.append (h13.append (h14.append (h15.append (h16))))))
  by_cases test : e.control ≠ 0#64
  · rw [if_pos test] at pre
    refine ⟨_,pre,⟨inv.mem,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
    all_goals try first | rw [if_pos test]; exact l16.jumped
    all_goals simp (disch := decide) only [m16,m15,m14,m13,m12,m11,m10,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin]
  · rw [if_neg test] at pre
    refine ⟨_,pre,⟨inv.mem,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
    all_goals try first | rw [if_neg test]; exact l16.fallen rfl
    all_goals simp (disch := decide) only [m16,m15,m14,m13,m12,m11,m10,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin]

theorem inspectFIN {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {e : Entry} (b : Boundary p s base state query out stop q)
    (inv : Candidate s t state query out q e) (pos : Live p s base t 17)
    (flags : t.regs.get? .x28 = some e.flags) :
    ∃ u, Prefix p base stop state query out q t ((pieces base query).fin) u ∧
      Candidate s u state query out q e ∧
      (if e.fin = 8#64 then Live p s base u 32 else Live p s base u 19) := by
  let m17 := t
  have l17 : Live p s base m17 17 := pos
  have left17 : m17.regs.get? .x28 = some (e.flags) := by
    simp (disch := decide) only [m17,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,inv.slot,flags]
  have h17 := op17 b l17 left17
  let m18 := writeAdvanced base 17 m17 .x29 (e.fin)
  have l18 : Live p s base m18 18 := l17.written .x29 _ rfl rfl
  have testValue : m18.regs.get? .x29 = some (e.fin) := by
    simp (disch := decide) only [m18,m17,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,inv.slot,flags]
  have compareValue : m18.regs.get? .x16 = some (8#64) := by
    simp (disch := decide) only [m18,m17,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,inv.slot,flags]
  have h18 := test18 b l18 testValue compareValue
  have pre := h17.append (h18)
  by_cases test : e.fin = 8#64
  · rw [if_pos test] at pre
    refine ⟨_,pre,⟨inv.mem,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals try first | rw [if_pos test]; exact l18.jumped
    all_goals simp (disch := decide) only [m18,m17,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,inv.slot]
  · rw [if_neg test] at pre
    refine ⟨_,pre,⟨inv.mem,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals try first | rw [if_neg test]; exact l18.fallen rfl
    all_goals simp (disch := decide) only [m18,m17,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,inv.slot]

end Libp2p.ConnPending.RISCV64
