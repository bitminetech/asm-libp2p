import Proofs.MuxFindRISCV64Return
import Proofs.ShellAddressRISCV64Operands
namespace Libp2p.MuxFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

open Libp2p.ShellAddress.RISCV64 (aligned_at)


structure Saved (s t : Machine) (state out : Address) (q : Request) : Prop where
  mem : t.mem = s.mem
  stateAt : t.regs.get? .x10 = some state
  outAt : t.regs.get? .x12 = some out
  table : t.regs.get? .x13 = some (BitVec.ofNat 64 q.table)
  id : t.regs.get? .x15 = some q.id
  side : t.regs.get? .x16 = some q.side
  stride : t.regs.get? .x17 = some 368#64
  none : t.regs.get? .x5 = some sentinel

theorem setup {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) :
    ∃ t, Prefix p base stop state query out q s (headerTrace base state query) t ∧
      Live p s base t 6 ∧ Saved s t state out q ∧ t.regs.get? .x14 = some (headIndex q.chain) := by
  let m0 := s
  have l0 : Live p s base m0 0 :=
    ⟨Stable.refl p s, b.image, by simpa [m0, sitePC, siteAt, sites] using b.pc⟩
  obtain ⟨table,_,head,id,side,_⟩ := b.data
  have stateSpan : state.toNat + q.extent ≤ 2^64 := b.stateExtent
  have querySpan : query.toNat + 24 ≤ 2^64 := b.queryExtent
  have size := header_fits b.valid
  have ptr0 : m0.regs.get? .x10 = some state := by
    simp (disch := decide) only [m0,writeAdvanced,finishAt,prepared,read_put_other,b.statePointer]
  let m1 := writeAdvanced base 0 m0 .x13 (BitVec.ofNat 64 q.table)
  have l1 : Live p s base m1 1 := l0.written .x13 _ rfl rfl
  have h0 := field_prefix b l0.stable l0.image 0 l0.pc
    (ptr := state) (address := state + 1312#64) (.Regidx 13) (.Regidx 10) 1312 rfl rfl
    (loan := Borrowed.header) (aligned_at state 1312 8 (Or.inr (Or.inr rfl)) b.stateAligned (by decide) (by omega))
    (fun u regs => reg10 u _ (prep_read ptr0 regs (by decide))) .x13 rfl (by decide) put13
  have value0 : mappedBytes (p.view m0) (state + 1312#64) 8 = BitVec.ofNat 64 q.table := table
  rw [value0, observe0 _ _ _ ptr0] at h0
  have ptr1 : m1.regs.get? .x11 = some query := by
    simp (disch := decide) only [m1,m0,writeAdvanced,finishAt,prepared,read_put_other,b.queryPointer]
  let m2 := writeAdvanced base 1 m1 .x14 (headIndex q.chain)
  have l2 : Live p s base m2 2 := l1.written .x14 _ rfl rfl
  have h1 := field_prefix b l1.stable l1.image 1 l1.pc
    (ptr := query) (address := query) (.Regidx 14) (.Regidx 11) 0 rfl (BitVec.add_zero _)
    (loan := Borrowed.head) b.queryAligned
    (fun u regs => reg11 u _ (prep_read ptr1 regs (by decide))) .x14 rfl (by decide) put14
  have value1 : mappedBytes (p.view m1) (query) 8 = headIndex q.chain := head
  rw [value1, observe1 _ _ _ ptr1] at h1
  have ptr2 : m2.regs.get? .x11 = some query := by
    simp (disch := decide) only [m2,m1,m0,writeAdvanced,finishAt,prepared,read_put_other,b.queryPointer]
  let m3 := writeAdvanced base 2 m2 .x15 (q.id)
  have l3 : Live p s base m3 3 := l2.written .x15 _ rfl rfl
  have h2 := field_prefix b l2.stable l2.image 2 l2.pc
    (ptr := query) (address := query + 8#64) (.Regidx 15) (.Regidx 11) 8 rfl rfl
    (loan := Borrowed.id) (aligned_at query 8 8 (Or.inr (Or.inr rfl)) b.queryAligned (by decide) (by omega))
    (fun u regs => reg11 u _ (prep_read ptr2 regs (by decide))) .x15 rfl (by decide) put15
  have value2 : mappedBytes (p.view m2) (query + 8#64) 8 = q.id := id
  rw [value2, observe2 _ _ _ ptr2] at h2
  have ptr3 : m3.regs.get? .x11 = some query := by
    simp (disch := decide) only [m3,m2,m1,m0,writeAdvanced,finishAt,prepared,read_put_other,b.queryPointer]
  let m4 := writeAdvanced base 3 m3 .x16 (q.side)
  have l4 : Live p s base m4 4 := l3.written .x16 _ rfl rfl
  have h3 := field_prefix b l3.stable l3.image 3 l3.pc
    (ptr := query) (address := query + 16#64) (.Regidx 16) (.Regidx 11) 16 rfl rfl
    (loan := Borrowed.side) (aligned_at query 16 8 (Or.inr (Or.inr rfl)) b.queryAligned (by decide) (by omega))
    (fun u regs => reg11 u _ (prep_read ptr3 regs (by decide))) .x16 rfl (by decide) put16
  have value3 : mappedBytes (p.view m3) (query + 16#64) 8 = q.side := side
  rw [value3, observe3 _ _ _ ptr3] at h3
  have h4 := constant_prefix b l4.stable l4.image 4 l4.pc (.Regidx 17) .x17 (by decide)
    rfl 368 rfl put17
  rw [observe_quiet _ _ _ (by decide)] at h4
  let m5 := writeAdvanced base 4 m4 .x17 368#64
  have l5 : Live p s base m5 5 := l4.written .x17 _ rfl rfl
  have h5 := constant_prefix b l5.stable l5.image 5 l5.pc (.Regidx 5) .x5 (by decide)
    rfl (-1) rfl put5
  rw [observe_quiet _ _ _ (by decide)] at h5
  let m6 := writeAdvanced base 5 m5 .x5 sentinel
  have l6 : Live p s base m6 6 := l5.written .x5 _ rfl rfl

  refine ⟨m6,h0.append (h1.append (h2.append (h3.append (h4.append h5)))),l6,?_,?_⟩
  · refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals simp (disch := decide) only [m6,m5,m4,m3,m2,m1,m0,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,b.statePointer,b.outPointer]
  · simp (disch := decide) only [m6,m5,m4,m3,m2,writeAdvanced,finishAt,prepared,read_put,read_put_other]

theorem recordAligned {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) {e : Entry} (inside : e ∈ q.chain)
    (d : Nat) (fits : d < 368) (aligned : d % 8 = 0) :
    (record state q e + BitVec.ofNat 64 d).toNat % 8 = 0 := by
  have stateSpan : state.toNat + q.extent ≤ 2^64 := b.stateExtent
  obtain ⟨_,a,cap⟩ := slot_bound b.valid inside
  unfold record location
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact aligned_at state _ 8 (Or.inr (Or.inr rfl)) b.stateAligned (by omega) (by omega)

end Libp2p.MuxFind.RISCV64
