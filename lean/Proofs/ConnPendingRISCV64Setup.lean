import Proofs.ConnPendingRISCV64Return
import Proofs.ShellAddressRISCV64Operands
namespace Libp2p.ConnPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

open Libp2p.ShellAddress.RISCV64 (aligned_at)


structure Initial (s t : Machine) (state query out : Address) (q : Request) : Prop where
  mem : t.mem = s.mem
  stateAt : t.regs.get? .x10 = some state
  queryAt : t.regs.get? .x11 = some query
  outAt : t.regs.get? .x12 = some out
  table : t.regs.get? .x13 = some (BitVec.ofNat 64 q.table)
  one : t.regs.get? .x15 = some 1#64
  cursor : t.regs.get? .x14 = some (headIndex q.chain)

structure Scanning (s t : Machine) (state query out : Address) (q : Request) : Prop where
  mem : t.mem = s.mem
  stateAt : t.regs.get? .x10 = some state
  queryAt : t.regs.get? .x11 = some query
  outAt : t.regs.get? .x12 = some out
  table : t.regs.get? .x13 = some (BitVec.ofNat 64 q.table)
  one : t.regs.get? .x15 = some 1#64
  stride : t.regs.get? .x17 = some 368#64
  none : t.regs.get? .x5 = some sentinel
  fin : t.regs.get? .x16 = some 8#64

structure Candidate (s t : Machine) (state query out : Address) (q : Request) (e : Entry) : Prop where
  mem : t.mem = s.mem
  stateAt : t.regs.get? .x10 = some state
  queryAt : t.regs.get? .x11 = some query
  outAt : t.regs.get? .x12 = some out
  table : t.regs.get? .x13 = some (BitVec.ofNat 64 q.table)
  one : t.regs.get? .x15 = some 1#64
  stride : t.regs.get? .x17 = some 368#64
  none : t.regs.get? .x5 = some sentinel
  fin : t.regs.get? .x16 = some 8#64
  slot : t.regs.get? .x7 = some (record state q e)

structure Found (p : Placement) (base : Address) (s t : Machine) (out value : Address) : Prop where
  live : Live p s base t 32
  mem : t.mem = s.mem
  outAt : t.regs.get? .x12 = some out
  valueAt : t.regs.get? .x15 = some value

theorem start {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) :
    ∃ u, Prefix p base stop state query out q s (startTrace base state query) u ∧
      Initial s u state query out q ∧
      (if q.pings ≠ 0#64 then Live p s base u 32 else Live p s base u 5) := by
  let m0 := s
  have l0 : Live p s base m0 0 :=
    ⟨Stable.refl p s, b.image, by simpa [m0, sitePC, siteAt, sites] using b.pc⟩
  have stateSpan : state.toNat + q.extent ≤ 2^64 := b.stateExtent
  have size := header_fits b.valid
  have querySpan : query.toNat + 1640 ≤ 2^64 := b.queryExtent
  have ptr0 : m0.regs.get? .x10 = some (state) := by
    simp (disch := decide) only [m0,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      b.statePointer,b.queryPointer,b.outPointer]
  have h0 := field_prefix b l0.stable l0.image 0 l0.pc
    (ptr := state) (address := state + 1312#64) (.Regidx 13) (.Regidx 10) 1312 rfl rfl
    (loan := Borrowed.header) (aligned_at state 1312 8 (Or.inr (Or.inr rfl)) b.stateAligned (by decide) (by omega))
    (fun u regs => reg10 u _ (prep_read ptr0 regs (by decide))) .x13 rfl (by decide) put13
  have value0 : mappedBytes (p.view m0) (state + 1312#64) 8 = BitVec.ofNat 64 q.table := b.data.1
  rw [value0, observe0 _ _ _ ptr0] at h0
  let m1 := writeAdvanced base 0 m0 .x13 (BitVec.ofNat 64 q.table)
  have l1 : Live p s base m1 1 := l0.written .x13 _ rfl rfl
  have ptr1 : m1.regs.get? .x11 = some (query) := by
    simp (disch := decide) only [m1,m0,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      b.statePointer,b.queryPointer,b.outPointer]
  have h1 := field_prefix b l1.stable l1.image 1 l1.pc
    (ptr := query) (address := query + 1520#64) (.Regidx 14) (.Regidx 11) 1520 rfl rfl
    (loan := Borrowed.head) (aligned_at query 1520 8 (Or.inr (Or.inr rfl)) b.queryAligned (by decide) (by omega))
    (fun u regs => reg11 u _ (prep_read ptr1 regs (by decide))) .x14 rfl (by decide) put14
  have value1 : mappedBytes (p.view m1) (query + 1520#64) 8 = headIndex q.chain := b.data.2.2.1
  rw [value1, observe1 _ _ _ ptr1] at h1
  let m2 := writeAdvanced base 1 m1 .x14 (headIndex q.chain)
  have l2 : Live p s base m2 2 := l1.written .x14 _ rfl rfl
  have h2 := constant_prefix b l2.stable l2.image 2 l2.pc (.Regidx 15) .x15 (by decide)
    rfl (1) rfl put15
  rw [observe_quiet _ _ _ (by decide)] at h2
  let m3 := writeAdvanced base 2 m2 .x15 (1#64)
  have l3 : Live p s base m3 3 := l2.written .x15 _ rfl rfl
  have ptr3 : m3.regs.get? .x11 = some (query) := by
    simp (disch := decide) only [m3,m2,m1,m0,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      b.statePointer,b.queryPointer,b.outPointer]
  have h3 := field_prefix b l3.stable l3.image 3 l3.pc
    (ptr := query) (address := query + 1496#64) (.Regidx 28) (.Regidx 11) 1496 rfl rfl
    (loan := Borrowed.pings) (aligned_at query 1496 8 (Or.inr (Or.inr rfl)) b.queryAligned (by decide) (by omega))
    (fun u regs => reg11 u _ (prep_read ptr3 regs (by decide))) .x28 rfl (by decide) put28
  have value3 : mappedBytes (p.view m3) (query + 1496#64) 8 = q.pings := b.data.2.2.2.1
  rw [value3, observe3 _ _ _ ptr3] at h3
  let m4 := writeAdvanced base 3 m3 .x28 (q.pings)
  have l4 : Live p s base m4 4 := l3.written .x28 _ rfl rfl
  have testValue : m4.regs.get? .x28 = some (q.pings) := by
    simp (disch := decide) only [m4,m3,m2,m1,m0,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      b.statePointer,b.queryPointer,b.outPointer]
  have h4 := test4 b l4 testValue
  have pre := h0.append (h1.append (h2.append (h3.append (h4))))
  by_cases test : q.pings ≠ 0#64
  · rw [if_pos test] at pre
    refine ⟨_,pre,⟨rfl,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals try first | rw [if_pos test]; exact l4.jumped
    all_goals simp (disch := decide) only [m4,m3,m2,m1,m0,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      b.statePointer,b.queryPointer,b.outPointer]
  · rw [if_neg test] at pre
    refine ⟨_,pre,⟨rfl,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals try first | rw [if_neg test]; exact l4.fallen rfl
    all_goals simp (disch := decide) only [m4,m3,m2,m1,m0,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      b.statePointer,b.queryPointer,b.outPointer]

theorem reset {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q)
    (inv : Initial s t state query out q) (pos : Live p s base t 5) :
    ∃ u, Prefix p base stop state query out q t (resetTrace base query) u ∧
      Initial s u state query out q ∧
      (if q.resets ≠ 0#64 then Live p s base u 32 else Live p s base u 7) := by
  let m5 := t
  have l5 : Live p s base m5 5 := pos
  have querySpan : query.toNat + 1640 ≤ 2^64 := b.queryExtent
  have ptr5 : m5.regs.get? .x11 = some (query) := by
    simp (disch := decide) only [m5,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.cursor]
  have h5 := field_prefix b l5.stable l5.image 5 l5.pc
    (ptr := query) (address := query + 1632#64) (.Regidx 28) (.Regidx 11) 1632 rfl rfl
    (loan := Borrowed.resets) (aligned_at query 1632 8 (Or.inr (Or.inr rfl)) b.queryAligned (by decide) (by omega))
    (fun u regs => reg11 u _ (prep_read ptr5 regs (by decide))) .x28 rfl (by decide) put28
  have value5 : mappedBytes (p.view m5) (query + 1632#64) 8 = q.resets := by
    have mem : m5.mem = s.mem := inv.mem
    simpa only [Placement.view,mem] using b.data.2.2.2.2.1
  rw [value5, observe5 _ _ _ ptr5] at h5
  let m6 := writeAdvanced base 5 m5 .x28 (q.resets)
  have l6 : Live p s base m6 6 := l5.written .x28 _ rfl rfl
  have testValue : m6.regs.get? .x28 = some (q.resets) := by
    simp (disch := decide) only [m6,m5,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.cursor]
  have h6 := test6 b l6 testValue
  have pre := h5.append (h6)
  by_cases test : q.resets ≠ 0#64
  · rw [if_pos test] at pre
    refine ⟨_,pre,⟨inv.mem,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals try first | rw [if_pos test]; exact l6.jumped
    all_goals simp (disch := decide) only [m6,m5,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.cursor]
  · rw [if_neg test] at pre
    refine ⟨_,pre,⟨inv.mem,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals try first | rw [if_neg test]; exact l6.fallen rfl
    all_goals simp (disch := decide) only [m6,m5,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.cursor]

theorem prepare {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q)
    (inv : Initial s t state query out q) (pos : Live p s base t 7) :
    ∃ u, Prefix p base stop state query out q t (setupTrace base) u ∧
      Scanning s u state query out q ∧
      u.regs.get? .x14 = some (headIndex q.chain) ∧ Live p s base u 10 := by
  let m7 := t
  have l7 : Live p s base m7 7 := pos
  have h7 := constant_prefix b l7.stable l7.image 7 l7.pc (.Regidx 17) .x17 (by decide)
    rfl (368) rfl put17
  rw [observe_quiet _ _ _ (by decide)] at h7
  let m8 := writeAdvanced base 7 m7 .x17 (368#64)
  have l8 : Live p s base m8 8 := l7.written .x17 _ rfl rfl
  have h8 := constant_prefix b l8.stable l8.image 8 l8.pc (.Regidx 5) .x5 (by decide)
    rfl (-1) rfl put5
  rw [observe_quiet _ _ _ (by decide)] at h8
  let m9 := writeAdvanced base 8 m8 .x5 (sentinel)
  have l9 : Live p s base m9 9 := l8.written .x5 _ rfl rfl
  have h9 := constant_prefix b l9.stable l9.image 9 l9.pc (.Regidx 16) .x16 (by decide)
    rfl (8) rfl put16
  rw [observe_quiet _ _ _ (by decide)] at h9
  let m10 := writeAdvanced base 9 m9 .x16 (8#64)
  have l10 : Live p s base m10 10 := l9.written .x16 _ rfl rfl
  have pre := h7.append (h8.append (h9))
  refine ⟨_,pre,⟨inv.mem,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,l10⟩
  all_goals simp (disch := decide) only [m10,m9,m8,m7,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.cursor] <;> rfl

theorem absent {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q)
    (inv : Scanning s t state query out q) (pos : Live p s base t 10)
    (cur : t.regs.get? .x14 = some sentinel) :
    ∃ u, Prefix p base stop state query out q t ((pieces base query).empty) u ∧
      Found p base s u out 0#64 := by
  let m10 := t
  have l10 : Live p s base m10 10 := pos
  have h10 := test10 b l10 cur inv.none
  rw [if_pos rfl] at h10
  let m31 := jumpAdvanced base 10 m10 (sitePC base 31)
  have l31 : Live p s base m31 31 := l10.jumped
  have h31 := constant_prefix b l31.stable l31.image 31 l31.pc (.Regidx 15) .x15 (by decide)
    rfl (0) rfl put15
  rw [observe_quiet _ _ _ (by decide)] at h31
  let m32 := writeAdvanced base 31 m31 .x15 (0#64)
  have l32 : Live p s base m32 32 := l31.written .x15 _ rfl rfl
  have pre := h10.append (h31)
  refine ⟨m32,pre,l32,inv.mem,?_,?_⟩
  all_goals simp (disch := decide) only [m32,m31,m10,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin]

theorem recordAligned {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) {e : Entry} (inside : e ∈ q.chain)
    (d : Nat) (fits : d < 368) (aligned : d % 8 = 0) :
    (record state q e + BitVec.ofNat 64 d).toNat % 8 = 0 := by
  have stateSpan : state.toNat + q.extent ≤ 2^64 := b.stateExtent
  obtain ⟨_,a,cap⟩ := slot_bound b.valid inside
  unfold record location
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact aligned_at state _ 8 (Or.inr (Or.inr rfl)) b.stateAligned (by omega) (by omega)

end Libp2p.ConnPending.RISCV64
