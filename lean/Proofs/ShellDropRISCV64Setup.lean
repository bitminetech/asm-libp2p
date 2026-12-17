import Proofs.ShellDropRISCV64Ops
import Proofs.ShellDropRISCV64Branches

import Proofs.ShellConnEventReference

namespace Libp2p.ShellDrop.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open ShellConnEvent
variable {err : Address} {l : Lease}

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

open Libp2p.ShellAddress.RISCV64 (aligned_at)

structure Checked (t : Machine) (state query err : Address) (q : Request) : Prop where
  request : t.regs.get? .x10 = some query
  pointer : t.regs.get? .x11 = some state
  cursor : t.regs.get? .x14 = some (BitVec.ofNat 64 q.cursor)
  count : t.regs.get? .x15 = some (BitVec.ofNat 64 q.count)
  length : t.regs.get? .x16 = some (BitVec.ofNat 64 q.length)
  errorPointer : t.regs.get? .x12 = some err

theorem Live.jumped {p : Placement} {s t : Machine} {base : Address} {i j : Fin 29}
    (l : Live p s base t i) : Live p s base (jumpAdvanced base i t (sitePC base j)) j :=
  ⟨stable_jump l.stable, l.image, pc_jumped _ _ _ _⟩

theorem Live.fallen {p : Placement} {s t : Machine} {base : Address} {i j : Fin 29}
    (l : Live p s base t i) (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    Live p s base (fallthrough base i t) j := by
  refine ⟨stable_fallthrough l.stable, l.image, ?_⟩
  rw [pc_fallen, sequentialTarget, sitePC, sitePC, BitVec.add_assoc, ← BitVec.ofNat_add, next]

theorem setup {p : Placement} {s : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query err stop q l) :
    ∃ t, Prefix p base stop state query err q s ([event base 0 (some (state,8)),event base 1 (some (state+8,8)),event base 2 (some (state+16,8)),event base 3,event base 4,event base 5,event base 6]) t ∧
      Live p s base t (if Fits q then 7 else 27) ∧ Checked t state query err q ∧ t.mem = s.mem := by
  let m0 := s
  have l0 : Live p s base m0 0 :=
    ⟨Stable.refl p s, b.image, by simpa [m0, sitePC, siteAt, sites] using b.pc⟩
  have bound : 24 ≤ q.extent := by
    have a := b.valid.header
    have c := b.valid.within
    unfold Request.cursor at c
    omega
  have ptr0 : m0.regs.get? .x11 = some state := by
    simp (disch := decide) only [m0,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, b.statePointer, b.queryPointer, b.errorPointer]
  let m1 := writeAdvanced base 0 m0 .x13 (BitVec.ofNat 64 q.extent)
  have l1 : Live p s base m1 1 := l0.written .x13 _ rfl rfl
  have h0 := field_prefix b l0.stable l0.image 0 l0.pc
    (ptr := state) (address := state) (.Regidx 13) (.Regidx 11) 0 rfl (BitVec.add_zero _)
    (loan := Borrowed.extent) b.stateAligned
    (fun u regs => reg11 u _ (prep_read ptr0 regs (by decide))) .x13 rfl (by decide) put13
  have value0 : mappedBytes (p.view m0) (state) 8 = BitVec.ofNat 64 q.extent := b.extentWord
  rw [value0, observe0 _ _ _ ptr0] at h0
  have ptr1 : m1.regs.get? .x11 = some state := by
    simp (disch := decide) only [m1, m0,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, b.statePointer, b.queryPointer, b.errorPointer]
  let m2 := writeAdvanced base 1 m1 .x14 (BitVec.ofNat 64 q.offset)
  have l2 : Live p s base m2 2 := l1.written .x14 _ rfl rfl
  have h1 := field_prefix b l1.stable l1.image 1 l1.pc
    (ptr := state) (address := state + 8#64) (.Regidx 14) (.Regidx 11) 8 rfl rfl
    (loan := Borrowed.offset) (aligned_at state 8 8 (Or.inr (Or.inr rfl)) b.stateAligned (by decide)
      (by have span : state.toNat + q.extent ≤ 2^64 := b.stateExtent; omega))
    (fun u regs => reg11 u _ (prep_read ptr1 regs (by decide))) .x14 rfl (by decide) put14
  have value1 : mappedBytes (p.view m1) (state + 8#64) 8 = BitVec.ofNat 64 q.offset := b.offsetWord
  rw [value1, observe1 _ _ _ ptr1] at h1
  have ptr2 : m2.regs.get? .x11 = some state := by
    simp (disch := decide) only [m2, m1, m0,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, b.statePointer, b.queryPointer, b.errorPointer]
  let m3 := writeAdvanced base 2 m2 .x15 (BitVec.ofNat 64 q.count)
  have l3 : Live p s base m3 3 := l2.written .x15 _ rfl rfl
  have h2 := field_prefix b l2.stable l2.image 2 l2.pc
    (ptr := state) (address := state + 16#64) (.Regidx 15) (.Regidx 11) 16 rfl rfl
    (loan := Borrowed.count) (aligned_at state 16 8 (Or.inr (Or.inr rfl)) b.stateAligned (by decide)
      (by have span : state.toNat + q.extent ≤ 2^64 := b.stateExtent; omega))
    (fun u regs => reg11 u _ (prep_read ptr2 regs (by decide))) .x15 rfl (by decide) put15
  have value2 : mappedBytes (p.view m2) (state + 16#64) 8 = BitVec.ofNat 64 q.count := b.countWord
  rw [value2, observe2 _ _ _ ptr2] at h2
  let m4 := writeAdvanced base 3 m3 .x16 (BitVec.ofNat 64 q.length)
  have l4 : Live p s base m4 4 := l3.written .x16 _ rfl rfl
  have h3 := constant_prefix b l3.stable l3.image 3 l3.pc (.Regidx 16) .x16 (by decide) rfl 32 rfl put16
  rw [observe_quiet _ _ _ (by decide)] at h3
  change Prefix p base stop state query err q m3 [event base 3] m4 at h3
  have off4 : m4.regs.get? .x14 = some (BitVec.ofNat 64 q.offset) := by
    simp (disch := decide) only [m4, m3, m2,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, b.offsetWord]
  have count4 : m4.regs.get? .x15 = some (BitVec.ofNat 64 q.count) := by
    simp (disch := decide) only [m4, m3,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, b.countWord]
  have h4 := op4 b l4 off4 count4
  rw [cursor_eq] at h4
  let m5 := writeAdvanced base 4 m4 .x14 (BitVec.ofNat 64 q.cursor)
  have l5 : Live p s base m5 5 := l4.written .x14 _ rfl rfl
  have size5 : m5.regs.get? .x13 = some (BitVec.ofNat 64 q.extent) := by
    simp (disch := decide) only [m5, m4, m3, m2, m1,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, b.extentWord]
  have c5 : m5.regs.get? .x14 = some (BitVec.ofNat 64 q.cursor) := read_written_same _ _ _ _ _ (by decide)
  have h5 := op5 b l5 size5 c5
  rw [room_eq b.valid] at h5
  let m6 := writeAdvanced base 5 m5 .x13 (BitVec.ofNat 64 q.room)
  have l6 : Live p s base m6 6 := l5.written .x13 _ rfl rfl
  have left : m6.regs.get? .x13 = some (BitVec.ofNat 64 q.room) := read_written_same _ _ _ _ _ (by decide)
  have len : m6.regs.get? .x16 = some (BitVec.ofNat 64 q.length) := by
    simp (disch := decide) only [m6, m5, m4,
      writeAdvanced, finishAt, prepared, read_put, read_put_other]
  have target : sitePC base 6 + sign_extend (m := 64) (84#13) = sitePC base 27 := by
    change base + 24#64 + 84#64 = base + 108#64
    rw [BitVec.add_assoc]
    rfl
  have h6 := below_prefix b l6.stable l6.image 6 l6.pc (.Regidx 13) (.Regidx 16)
    (BitVec.ofNat 64 q.room) (BitVec.ofNat 64 q.length) 84 rfl
    (fun u regs => reg13 u _ (prep_read left regs (by decide)))
    (fun u regs => reg16 u _ (prep_read len regs (by decide)))
    target (evenOffset base 108 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h6
  have below : (BitVec.ofNat 64 q.room).toNat < (BitVec.ofNat 64 q.length).toNat ↔ ¬Fits q := by
    rw [← room_test b.valid, Nat.not_le]
  have properties (t : Machine) (same : ∀ r, r ≠ .PC → r ≠ .nextPC → t.regs.get? r = m6.regs.get? r) :
      Checked t state query err q := by
    constructor <;> simp (disch := decide) only [same, m6,m5,m4,m3,m2,m1,m0, writeAdvanced,
      finishAt, prepared, read_put, read_put_other, b.statePointer, b.queryPointer, b.errorPointer]
  by_cases ok : Fits q
  · rw [if_neg (fun h => below.mp h ok)] at h6
    refine ⟨_, h0.append (h1.append (h2.append (h3.append (h4.append (h5.append (h6)))))), ?_, properties _ (reg_fallen _ _ _), rfl⟩
    rw [if_pos ok]
    exact l6.fallen rfl
  · rw [if_pos (below.mpr ok)] at h6
    refine ⟨_, h0.append (h1.append (h2.append (h3.append (h4.append (h5.append (h6)))))), ?_, properties _ (reg_jumped _ _ _ _), rfl⟩
    rw [if_neg ok]
    exact l6.jumped

end Libp2p.ShellDrop.RISCV64
