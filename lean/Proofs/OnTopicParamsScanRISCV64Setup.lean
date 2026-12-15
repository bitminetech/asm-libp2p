import Proofs.TopicGetScanRISCV64Return
import Proofs.ShellAddressRISCV64Operands
namespace Libp2p.OnTopicParamsSearch.RISCV64
open Libp2p.TopicGet.Scan.RISCV64
open Libp2p.TopicFind
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

open Libp2p.ShellAddress.RISCV64 (aligned_at)


structure Saved (s t : Machine) (state query out : Address) (q : Request) (i : Nat) : Prop where
  mem : t.mem = s.mem
  outAt : t.regs.get? .x12 = some out
  cursor : t.regs.get? .x13 = some (record state q i)
  limit : t.regs.get? .x14 = some (BitVec.ofNat 64 q.entries.length)
  count : t.regs.get? .x15 = some (BitVec.ofNat 64 q.count)
  data : t.regs.get? .x16 = some (proposal query q)
  index : t.regs.get? .x17 = some (BitVec.ofNat 64 i)

structure Found (s t : Machine) (state query out : Address) (q : Request) (value : Address) : Prop where
  mem : t.mem = s.mem
  outAt : t.regs.get? .x12 = some out
  result : t.regs.get? .x17 = some value
  absent : value = sentinel → t.regs.get? .x13 = some (record state q q.entries.length) ∧
    t.regs.get? .x14 = some (BitVec.ofNat 64 q.entries.length) ∧
    t.regs.get? .x16 = some (proposal query q)
  present : value ≠ sentinel → value.toNat < q.entries.length ∧
    t.regs.get? .x13 = some (record state q value.toNat) ∧
      t.regs.get? .x16 = some (proposal query q)

theorem recordAligned {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) {i : Nat}
    (inside : i < q.entries.length) : (record state q i).toNat % 8 = 0 := by
  have stateSpan : state.toNat + q.extent ≤ 2^64 := b.stateExtent
  have fit := b.valid.table
  have a := b.valid.aligned
  exact aligned_at state _ 8 (Or.inr (Or.inr rfl)) b.stateAligned (by omega) (by omega)

theorem setup {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) :
    ∃ t, Prefix p base stop state query out q s (headerTrace base state query) t ∧
      Live p s base t 7 ∧ Saved s t state query out q 0 := by
  let m0 := s
  have l0 : Live p s base m0 0 :=
    ⟨Stable.refl p s, b.image, by simpa [m0, sitePC, siteAt, sites] using b.pc⟩
  obtain ⟨table,count,head,_,_⟩ := b.data
  have stateSpan : state.toNat + q.extent ≤ 2^64 := b.stateExtent
  have size := b.valid.header
  have ptr0 : m0.regs.get? .x10 = some (state) := b.statePointer
  have h0 := field_prefix b l0.stable l0.image 0 l0.pc
    (ptr := state) (address := state + 1344#64) (.Regidx 13) (.Regidx 10) 1344 rfl rfl
    (loan := Borrowed.header) (aligned_at state 1344 8 (Or.inr (Or.inr rfl)) b.stateAligned (by decide) (by omega))
    (fun u regs => reg10 u _ (prep_read ptr0 regs (by decide))) .x13 rfl (by decide) put13
  have value0 : mappedBytes (p.view m0) (state + 1344#64) 8 = BitVec.ofNat 64 q.table := table
  rw [value0,observe0 _ _ _ ptr0] at h0
  let m1 := writeAdvanced base 0 m0 .x13 (BitVec.ofNat 64 q.table)
  have l1 : Live p s base m1 1 := l0.written .x13 _ rfl rfl
  have v1 : m1.regs.get? .x13 = some (BitVec.ofNat 64 q.table) := read_written_same _ _ _ _ _ (by decide)
  have left1 : m1.regs.get? .x13 = some (BitVec.ofNat 64 q.table) := v1
  have right1 : m1.regs.get? .x10 = some (state) := by
    simp (disch := decide) only [m1,m0,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,b.statePointer]
  have h1 := op1 b l1 left1 right1
  let m2 := writeAdvanced base 1 m1 .x13 (BitVec.ofNat 64 q.table + state)
  have l2 : Live p s base m2 2 := l1.written .x13 _ rfl rfl
  have v2 : m2.regs.get? .x13 = some (BitVec.ofNat 64 q.table + state) := read_written_same _ _ _ _ _ (by decide)
  have ptr2 : m2.regs.get? .x10 = some (state) := by
    simp (disch := decide) only [m2,m1,m0,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,b.statePointer]
  have h2 := field_prefix b l2.stable l2.image 2 l2.pc
    (ptr := state) (address := state + 1352#64) (.Regidx 14) (.Regidx 10) 1352 rfl rfl
    (loan := Borrowed.count) (aligned_at state 1352 8 (Or.inr (Or.inr rfl)) b.stateAligned (by decide) (by omega))
    (fun u regs => reg10 u _ (prep_read ptr2 regs (by decide))) .x14 rfl (by decide) put14
  have value2 : mappedBytes (p.view m2) (state + 1352#64) 8 = BitVec.ofNat 64 q.entries.length := count
  rw [value2,observe2 _ _ _ ptr2] at h2
  let m3 := writeAdvanced base 2 m2 .x14 (BitVec.ofNat 64 q.entries.length)
  have l3 : Live p s base m3 3 := l2.written .x14 _ rfl rfl
  have v3 : m3.regs.get? .x14 = some (BitVec.ofNat 64 q.entries.length) := read_written_same _ _ _ _ _ (by decide)
  have ptr3 : m3.regs.get? .x11 = some (query) := by
    simp (disch := decide) only [m3,m2,m1,m0,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,b.queryPointer]
  have h3 := field_prefix b l3.stable l3.image 3 l3.pc
    (ptr := query) (address := query) (.Regidx 15) (.Regidx 11) 0 rfl (BitVec.add_zero _)
    (loan := Borrowed.head) (b.queryAligned)
    (fun u regs => reg11 u _ (prep_read ptr3 regs (by decide))) .x15 rfl (by decide) put15
  have value3 : mappedBytes (p.view m3) (query) 8 = BitVec.ofNat 64 q.raw := head
  rw [value3,observe3 _ _ _ ptr3] at h3
  let m4 := writeAdvanced base 3 m3 .x15 (BitVec.ofNat 64 q.raw)
  have l4 : Live p s base m4 4 := l3.written .x15 _ rfl rfl
  have v4 : m4.regs.get? .x15 = some (BitVec.ofNat 64 q.raw) := read_written_same _ _ _ _ _ (by decide)
  have h4 := op4 b l4 v4
  rw [count_eq] at h4
  let m5 := writeAdvanced base 4 m4 .x15 (BitVec.ofNat 64 q.count)
  have l5 : Live p s base m5 5 := l4.written .x15 _ rfl rfl
  have ptr5 : m5.regs.get? .x11 = some query := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,m0,writeAdvanced,finishAt,prepared,
      read_put_other,b.queryPointer]
  have h5 := op5 b l5 ptr5
  let m6 := writeAdvanced base 5 m5 .x16 (query + 8#64)
  have l6 : Live p s base m6 6 := l5.written .x16 _ rfl rfl
  have h6 := constant_prefix b l6.stable l6.image 6 l6.pc (.Regidx 17) .x17 (by decide)
    rfl 0 rfl put17
  rw [observe_quiet _ _ _ (by decide)] at h6
  let m7 := writeAdvanced base 6 m6 .x17 0#64
  have l7 : Live p s base m7 7 := l6.written .x17 _ rfl rfl
  refine ⟨m7,h0.append (h1.append (h2.append (h3.append (h4.append (h5.append h6))))),l7,⟨rfl,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals simp (disch := decide) [m7,m6,m5,m4,m3,m2,m1,m0,writeAdvanced,finishAt,
    prepared,read_put,read_put_other,b.outPointer,record,proposal,BitVec.add_comm]

end Libp2p.OnTopicParamsSearch.RISCV64
