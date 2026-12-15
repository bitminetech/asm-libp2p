import Proofs.IdxFindAccess
import Proofs.IdxFindRISCV64Return
import Proofs.ShellAddressRISCV64Operands
namespace Libp2p.IdxFind.RISCV64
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
  idx : t.regs.get? .x14 = some (state + BitVec.ofNat 64 q.index)
  count : t.regs.get? .x15 = some (BitVec.ofNat 64 q.count)
  data : t.regs.get? .x16 = some (proposal query q)
  slot : t.regs.get? .x28 = some (BitVec.ofNat 64 (pos q i))
  stride : t.regs.get? .x29 = some (BitVec.ofNat 64 q.stride)
  table : t.regs.get? .x30 = some (state + BitVec.ofNat 64 q.table)
  limit : t.regs.get? .x31 = some (BitVec.ofNat 64 q.slots)

structure Found (s t : Machine) (out value : Address) : Prop where
  mem : t.mem = s.mem
  outAt : t.regs.get? .x12 = some out
  result : t.regs.get? .x17 = some value

theorem recordAligned {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) {i : Nat}
    (inside : i < q.entries.length) : (record state q i).toNat % 8 = 0 := by
  have stateSpan : state.toNat + q.extent ≤ 2^64 := b.stateExtent
  have fit := record_bound b.valid inside
  have a := b.valid.aligned
  have stride := b.valid.alignedStride
  apply aligned_at state _ 8 (Or.inr (Or.inr rfl)) b.stateAligned _ (by omega)
  rw [Nat.add_mod, Nat.mul_mod, stride, a]
  simp

theorem slotAligned {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (i : Nat) :
    (cell state q i).toNat % 4 = 0 := by
  have stateSpan : state.toNat + q.extent ≤ 2^64 := b.stateExtent
  have fit := cell_bound b.valid i
  have a := b.valid.alignedIndex
  exact aligned_at state _ 4 (Or.inr (Or.inl rfl)) b.stateAligned (by omega) (by omega)

theorem setup {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) :
    ∃ t, Prefix p base stop state query out q s (headerTrace base state query) t ∧
      Live p s base t 9 ∧ Saved s t state query out q 0 := by
  let m0 := s
  have l0 : Live p s base m0 0 :=
    ⟨Stable.refl p s, b.image, by simpa [m0, sitePC, siteAt, sites] using b.pc⟩
  obtain ⟨idx,slots,table,stride,homeAt,count,_,_⟩ := b.data
  have querySpan : query.toNat + 80 ≤ 2^64 := b.queryExtent
  have ptr0 : m0.regs.get? .x11 = some query := by
    simp (disch := decide) only [m0,writeAdvanced,finishAt,prepared,fallthrough,read_put_other,b.queryPointer]
  have h0 := field_prefix b l0.stable l0.image 0 l0.pc
    (ptr := query) (address := query) (.Regidx 14) (.Regidx 11) 0 rfl (BitVec.add_zero _)
    (loan := by simpa using (Borrowed.header (q := q) (state := state) (query := query) 0 (by decide)))
    (b.queryAligned)
    (fun u regs => reg11 u _ (prep_read ptr0 regs (by decide))) .x14 rfl (by decide) put14
  have value0 : mappedBytes (p.view m0) (query) 8 = BitVec.ofNat 64 q.index := idx
  rw [value0,observe0 _ _ _ ptr0] at h0
  let m1 := writeAdvanced base 0 m0 .x14 (BitVec.ofNat 64 q.index)
  have l1 : Live p s base m1 1 := l0.written .x14 _ rfl rfl
  have v1 : m1.regs.get? .x14 = some (BitVec.ofNat 64 q.index) := read_written_same _ _ _ _ _ (by decide)
  have state1 : m1.regs.get? .x10 = some state := by
    simp (disch := decide) only [m1,m0,writeAdvanced,finishAt,prepared,fallthrough,read_put_other,b.statePointer]
  have h1 := op1 b l1 v1 state1
  let m2 := writeAdvanced base 1 m1 .x14 (BitVec.ofNat 64 q.index + state)
  have l2 : Live p s base m2 2 := l1.written .x14 _ rfl rfl
  have ptr2 : m2.regs.get? .x11 = some query := by
    simp (disch := decide) only [m2,m1,m0,writeAdvanced,finishAt,prepared,fallthrough,read_put_other,b.queryPointer]
  have h2 := field_prefix b l2.stable l2.image 2 l2.pc
    (ptr := query) (address := query + 8#64) (.Regidx 31) (.Regidx 11) 8 rfl rfl
    (loan := Borrowed.header 1 (by decide))
    (aligned_at query 8 8 (Or.inr (Or.inr rfl)) b.queryAligned (by decide) (by omega))
    (fun u regs => reg11 u _ (prep_read ptr2 regs (by decide))) .x31 rfl (by decide) put31
  have value2 : mappedBytes (p.view m2) (query + 8#64) 8 = BitVec.ofNat 64 q.slots := slots
  rw [value2,observe2 _ _ _ ptr2] at h2
  let m3 := writeAdvanced base 2 m2 .x31 (BitVec.ofNat 64 q.slots)
  have l3 : Live p s base m3 3 := l2.written .x31 _ rfl rfl
  have ptr3 : m3.regs.get? .x11 = some query := by
    simp (disch := decide) only [m3,m2,m1,m0,writeAdvanced,finishAt,prepared,fallthrough,read_put_other,b.queryPointer]
  have h3 := field_prefix b l3.stable l3.image 3 l3.pc
    (ptr := query) (address := query + 16#64) (.Regidx 30) (.Regidx 11) 16 rfl rfl
    (loan := Borrowed.header 2 (by decide))
    (aligned_at query 16 8 (Or.inr (Or.inr rfl)) b.queryAligned (by decide) (by omega))
    (fun u regs => reg11 u _ (prep_read ptr3 regs (by decide))) .x30 rfl (by decide) put30
  have value3 : mappedBytes (p.view m3) (query + 16#64) 8 = BitVec.ofNat 64 q.table := table
  rw [value3,observe3 _ _ _ ptr3] at h3
  let m4 := writeAdvanced base 3 m3 .x30 (BitVec.ofNat 64 q.table)
  have l4 : Live p s base m4 4 := l3.written .x30 _ rfl rfl
  have v4 : m4.regs.get? .x30 = some (BitVec.ofNat 64 q.table) := read_written_same _ _ _ _ _ (by decide)
  have state4 : m4.regs.get? .x10 = some state := by
    simp (disch := decide) only [m4,m3,m2,m1,m0,writeAdvanced,finishAt,prepared,fallthrough,read_put_other,b.statePointer]
  have h4 := op4 b l4 v4 state4
  let m5 := writeAdvanced base 4 m4 .x30 (BitVec.ofNat 64 q.table + state)
  have l5 : Live p s base m5 5 := l4.written .x30 _ rfl rfl
  have ptr5 : m5.regs.get? .x11 = some query := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,m0,writeAdvanced,finishAt,prepared,fallthrough,read_put_other,b.queryPointer]
  have h5 := field_prefix b l5.stable l5.image 5 l5.pc
    (ptr := query) (address := query + 24#64) (.Regidx 29) (.Regidx 11) 24 rfl rfl
    (loan := Borrowed.header 3 (by decide))
    (aligned_at query 24 8 (Or.inr (Or.inr rfl)) b.queryAligned (by decide) (by omega))
    (fun u regs => reg11 u _ (prep_read ptr5 regs (by decide))) .x29 rfl (by decide) put29
  have value5 : mappedBytes (p.view m5) (query + 24#64) 8 = BitVec.ofNat 64 q.stride := stride
  rw [value5,observe5 _ _ _ ptr5] at h5
  let m6 := writeAdvanced base 5 m5 .x29 (BitVec.ofNat 64 q.stride)
  have l6 : Live p s base m6 6 := l5.written .x29 _ rfl rfl
  have ptr6 : m6.regs.get? .x11 = some query := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,m0,writeAdvanced,finishAt,prepared,fallthrough,read_put_other,b.queryPointer]
  have h6 := field_prefix b l6.stable l6.image 6 l6.pc
    (ptr := query) (address := query + 32#64) (.Regidx 28) (.Regidx 11) 32 rfl rfl
    (loan := Borrowed.header 4 (by decide))
    (aligned_at query 32 8 (Or.inr (Or.inr rfl)) b.queryAligned (by decide) (by omega))
    (fun u regs => reg11 u _ (prep_read ptr6 regs (by decide))) .x28 rfl (by decide) put28
  have value6 : mappedBytes (p.view m6) (query + 32#64) 8 = BitVec.ofNat 64 (home q) := homeAt
  rw [value6,observe6 _ _ _ ptr6] at h6
  let m7 := writeAdvanced base 6 m6 .x28 (BitVec.ofNat 64 (home q))
  have l7 : Live p s base m7 7 := l6.written .x28 _ rfl rfl
  have ptr7 : m7.regs.get? .x11 = some query := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,m0,writeAdvanced,finishAt,prepared,fallthrough,read_put_other,b.queryPointer]
  have h7 := field_prefix b l7.stable l7.image 7 l7.pc
    (ptr := query) (address := query + 40#64) (.Regidx 15) (.Regidx 11) 40 rfl rfl
    (loan := Borrowed.header 5 (by decide))
    (aligned_at query 40 8 (Or.inr (Or.inr rfl)) b.queryAligned (by decide) (by omega))
    (fun u regs => reg11 u _ (prep_read ptr7 regs (by decide))) .x15 rfl (by decide) put15
  have value7 : mappedBytes (p.view m7) (query + 40#64) 8 = BitVec.ofNat 64 q.count := count
  rw [value7,observe7 _ _ _ ptr7] at h7
  let m8 := writeAdvanced base 7 m7 .x15 (BitVec.ofNat 64 q.count)
  have l8 : Live p s base m8 8 := l7.written .x15 _ rfl rfl
  have ptr8 : m8.regs.get? .x11 = some query := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,m0,writeAdvanced,finishAt,prepared,fallthrough,read_put_other,b.queryPointer]
  have h8 := op8 b l8 ptr8
  let m9 := writeAdvanced base 8 m8 .x16 (query + 48#64)
  have l9 : Live p s base m9 9 := l8.written .x16 _ rfl rfl
  refine ⟨m9,h0.append (h1.append (h2.append (h3.append (h4.append (h5.append (h6.append (h7.append (h8)))))))),l9,⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals simp (disch := decide) [m9,m8,m7,m6,m5,m4,m3,m2,m1,m0,writeAdvanced,finishAt,prepared,fallthrough,read_put_other,read_put,b.outPointer,proposal,initial,BitVec.add_comm]

end Libp2p.IdxFind.RISCV64
