import Proofs.ShellEventRISCV64Ops
import Proofs.ShellEventRISCV64Branches

import Proofs.ShellEventReference

namespace Libp2p.ShellEvent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

open Libp2p.ShellAddress.RISCV64 (aligned_at)

structure Checked (t : Machine) (state : Address) (q : Request) : Prop where
  pointer : t.regs.get? .x10 = some state
  cursor : t.regs.get? .x13 = some (BitVec.ofNat 64 q.cursor)
  count : t.regs.get? .x14 = some (BitVec.ofNat 64 q.count)
  length : t.regs.get? .x15 = some (BitVec.ofNat 64 q.length)
  kind : t.regs.get? .x16 = some q.kind

theorem Live.jumped {p : Placement} {s t : Machine} {base : Address} {i j : Fin 23}
    (l : Live p s base t i) : Live p s base (jumpAdvanced base i t (sitePC base j)) j :=
  ⟨stable_jump l.stable, l.image, pc_jumped _ _ _ _⟩

theorem Live.fallen {p : Placement} {s t : Machine} {base : Address} {i j : Fin 23}
    (l : Live p s base t i) (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    Live p s base (fallthrough base i t) j := by
  refine ⟨stable_fallthrough l.stable, l.image, ?_⟩
  rw [pc_fallen, sequentialTarget, sitePC, sitePC, BitVec.add_assoc, ← BitVec.ofNat_add, next]

theorem setup {p : Placement} {s : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) :
    ∃ t, Prefix p base stop state query q s (checkTrace base state query) t ∧
      Live p s base t (if Fits q then 8 else 21) ∧ Checked t state q ∧ t.mem = s.mem := by
  let m0 := s
  have l0 : Live p s base m0 0 :=
    ⟨Stable.refl p s, b.image, by simpa [m0, sitePC, siteAt, sites] using b.pc⟩
  have bound : 24 ≤ q.extent := by
    have a := b.valid.header
    have c := b.valid.within
    unfold Request.cursor at c
    omega
  have ptr0 : m0.regs.get? .x10 = some state := by
    simp (disch := decide) only [m0,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, b.statePointer]
  let m1 := writeAdvanced base 0 m0 .x12 (BitVec.ofNat 64 q.extent)
  have l1 : Live p s base m1 1 := l0.written .x12 _ rfl rfl
  have h0 := field_prefix b l0.stable l0.image 0 l0.pc
    (ptr := state) (address := state) (.Regidx 12) (.Regidx 10) 0 rfl (BitVec.add_zero _)
    (loan := Borrowed.extent) b.stateAligned
    (fun u regs => reg10 u _ (prep_read ptr0 regs (by decide))) .x12 rfl (by decide) put12
  have value0 : mappedBytes (p.view m0) (state) 8 = BitVec.ofNat 64 q.extent := b.extentWord
  rw [value0, observe0 _ _ _ ptr0] at h0
  have ptr1 : m1.regs.get? .x10 = some state := by
    simp (disch := decide) only [m1, m0,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, b.statePointer]
  let m2 := writeAdvanced base 1 m1 .x13 (BitVec.ofNat 64 q.offset)
  have l2 : Live p s base m2 2 := l1.written .x13 _ rfl rfl
  have h1 := field_prefix b l1.stable l1.image 1 l1.pc
    (ptr := state) (address := state + 8#64) (.Regidx 13) (.Regidx 10) 8 rfl rfl
    (loan := Borrowed.offset) (aligned_at state 8 8 (Or.inr (Or.inr rfl)) b.stateAligned (by decide)
      (by have span : state.toNat + q.extent ≤ 2^64 := b.stateExtent; omega))
    (fun u regs => reg10 u _ (prep_read ptr1 regs (by decide))) .x13 rfl (by decide) put13
  have value1 : mappedBytes (p.view m1) (state + 8#64) 8 = BitVec.ofNat 64 q.offset := b.offsetWord
  rw [value1, observe1 _ _ _ ptr1] at h1
  have ptr2 : m2.regs.get? .x10 = some state := by
    simp (disch := decide) only [m2, m1, m0,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, b.statePointer]
  let m3 := writeAdvanced base 2 m2 .x14 (BitVec.ofNat 64 q.count)
  have l3 : Live p s base m3 3 := l2.written .x14 _ rfl rfl
  have h2 := field_prefix b l2.stable l2.image 2 l2.pc
    (ptr := state) (address := state + 16#64) (.Regidx 14) (.Regidx 10) 16 rfl rfl
    (loan := Borrowed.count) (aligned_at state 16 8 (Or.inr (Or.inr rfl)) b.stateAligned (by decide)
      (by have span : state.toNat + q.extent ≤ 2^64 := b.stateExtent; omega))
    (fun u regs => reg10 u _ (prep_read ptr2 regs (by decide))) .x14 rfl (by decide) put14
  have value2 : mappedBytes (p.view m2) (state + 16#64) 8 = BitVec.ofNat 64 q.count := b.countWord
  rw [value2, observe2 _ _ _ ptr2] at h2
  have ptr3 : m3.regs.get? .x11 = some query := by
    simp (disch := decide) only [m3, m2, m1, m0,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, b.queryPointer]
  let m4 := writeAdvanced base 3 m3 .x15 (BitVec.ofNat 64 q.length)
  have l4 : Live p s base m4 4 := l3.written .x15 _ rfl rfl
  have h3 := field_prefix b l3.stable l3.image 3 l3.pc
    (ptr := query) (address := query) (.Regidx 15) (.Regidx 11) 0 rfl (BitVec.add_zero _)
    (loan := Borrowed.size) b.queryAligned
    (fun u regs => reg11 u _ (prep_read ptr3 regs (by decide))) .x15 rfl (by decide) put15
  have value3 : mappedBytes (p.view m3) (query) 8 = BitVec.ofNat 64 q.length := b.sizeWord
  rw [value3, observe3 _ _ _ ptr3] at h3
  have ptr4 : m4.regs.get? .x11 = some query := by
    simp (disch := decide) only [m4, m3, m2, m1, m0,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, b.queryPointer]
  let m5 := writeAdvanced base 4 m4 .x16 (q.kind)
  have l5 : Live p s base m5 5 := l4.written .x16 _ rfl rfl
  have h4 := field_prefix b l4.stable l4.image 4 l4.pc
    (ptr := query) (address := query + 8#64) (.Regidx 16) (.Regidx 11) 8 rfl rfl
    (loan := Borrowed.kind) (aligned_at query 8 8 (Or.inr (Or.inr rfl)) b.queryAligned (by decide)
      (by have span : query.toNat + 16 ≤ 2^64 := b.queryExtent; omega))
    (fun u regs => reg11 u _ (prep_read ptr4 regs (by decide))) .x16 rfl (by decide) put16
  have value4 : mappedBytes (p.view m4) (query + 8#64) 8 = q.kind := b.kindWord
  rw [value4, observe4 _ _ _ ptr4] at h4
  have off5 : m5.regs.get? .x13 = some (BitVec.ofNat 64 q.offset) := by
    simp (disch := decide) only [m5, m4, m3, m2,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, b.offsetWord]
  have count5 : m5.regs.get? .x14 = some (BitVec.ofNat 64 q.count) := by
    simp (disch := decide) only [m5, m4, m3,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, b.countWord]
  have h5 := op5 b l5 off5 count5
  rw [cursor_eq] at h5
  let m6 := writeAdvanced base 5 m5 .x13 (BitVec.ofNat 64 q.cursor)
  have l6 : Live p s base m6 6 := l5.written .x13 _ rfl rfl
  have size6 : m6.regs.get? .x12 = some (BitVec.ofNat 64 q.extent) := by
    simp (disch := decide) only [m6, m5, m4, m3, m2, m1,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, b.extentWord]
  have c6 : m6.regs.get? .x13 = some (BitVec.ofNat 64 q.cursor) := read_written_same _ _ _ _ _ (by decide)
  have h6 := op6 b l6 size6 c6
  rw [room_eq b.valid] at h6
  let m7 := writeAdvanced base 6 m6 .x12 (BitVec.ofNat 64 q.room)
  have l7 : Live p s base m7 7 := l6.written .x12 _ rfl rfl
  have left : m7.regs.get? .x12 = some (BitVec.ofNat 64 q.room) := read_written_same _ _ _ _ _ (by decide)
  have len : m7.regs.get? .x15 = some (BitVec.ofNat 64 q.length) := by
    simp (disch := decide) only [m7, m6, m5, m4,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, b.sizeWord]
  have target : sitePC base 7 + sign_extend (m := 64) (38#13) = sitePC base 21 := by
    change base + 16#64 + 38#64 = base + 54#64
    rw [BitVec.add_assoc]
    rfl
  have h7 := below_prefix b l7.stable l7.image 7 l7.pc (.Regidx 12) (.Regidx 15)
    (BitVec.ofNat 64 q.room) (BitVec.ofNat 64 q.length) 38 rfl
    (fun u regs => reg12 u _ (prep_read left regs (by decide)))
    (fun u regs => reg15 u _ (prep_read len regs (by decide)))
    target (evenOffset base 54 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h7
  have below : (BitVec.ofNat 64 q.room).toNat < (BitVec.ofNat 64 q.length).toNat ↔ ¬Fits q := by
    rw [← room_test b.valid, Nat.not_le]
  have properties (t : Machine) (same : ∀ r, r ≠ .PC → r ≠ .nextPC → t.regs.get? r = m7.regs.get? r) :
      Checked t state q := by
    constructor <;> simp (disch := decide) only [same, m7,m6,m5,m4,m3,m2,m1,m0, writeAdvanced,
      finishAt, prepared, read_put, read_put_other, b.statePointer]
  by_cases ok : Fits q
  · rw [if_neg (fun h => below.mp h ok)] at h7
    refine ⟨_, h0.append (h1.append (h2.append (h3.append (h4.append (h5.append (h6.append (h7))))))), ?_, properties _ (reg_fallen _ _ _), rfl⟩
    rw [if_pos ok]
    exact l7.fallen rfl
  · rw [if_pos (below.mpr ok)] at h7
    refine ⟨_, h0.append (h1.append (h2.append (h3.append (h4.append (h5.append (h6.append (h7))))))), ?_, properties _ (reg_jumped _ _ _ _), rfl⟩
    rw [if_neg ok]
    exact l7.jumped

end Libp2p.ShellEvent.RISCV64
