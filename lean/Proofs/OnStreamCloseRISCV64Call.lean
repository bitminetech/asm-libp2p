import Proofs.OnStreamCloseRISCV64Ops
import Proofs.ShellAddressRISCV64Operands

namespace Libp2p.OnStreamClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
open Libp2p.ShellAddress.RISCV64 (aligned_at)
open Libp2p.Slot (low32 high32)

set_option maxRecDepth 5500
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

theorem recordAligned {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (inside : inTable q)
    (d : Nat) (fits : d < 368) (aligned : d % 8 = 0) :
    (record state q + BitVec.ofNat 64 d).toNat % 8 = 0 := by
  have stateSpan : state.toNat + q.extent ≤ 2^64 := b.stateExtent
  obtain ⟨_,a,cap⟩ := slot_bound b.valid inside
  unfold record
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact aligned_at state _ 8 (Or.inr (Or.inr rfl)) b.stateAligned (by omega) (by omega)

theorem call {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) :
    ∃ final, ClosedExecution base stop (PeerSafe p base state query out stop q)
      s (publicTrace base state query q) final ∧ Stable p s final ∧
      final.regs.get? .x10 = some 0#64 ∧ final.mem = (expected p s out q).mem := by
  let m0 := s
  have l0 : Live p s base m0 0 :=
    ⟨Stable.refl p s, b.image, by simpa [m0, sitePC, siteAt, sites] using b.pc⟩
  have stateSpan : state.toNat + q.extent ≤ 2^64 := b.stateExtent
  have querySpan : query.toNat + 24 ≤ 2^64 := b.queryExtent
  have size := header_fits b.valid
  obtain ⟨handle,count,table,data⟩ := b.data
  have ptr0 : m0.regs.get? .x11 = some (query) := b.queryPointer
  have h0 := field_prefix b l0.stable l0.image 0 l0.pc
    (ptr := query) (address := query + 16#64) (.Regidx 14) (.Regidx 11) 16 rfl rfl
    (loan := Borrowed.handle) (aligned_at query 16 8 (Or.inr (Or.inr rfl)) b.queryAligned (by decide) (by omega))
    (fun u regs => reg11 u _ (prep_read ptr0 regs (by decide))) .x14 rfl (by decide) put14
  have value0 : mappedBytes (p.view m0) (query + 16#64) 8 = q.handle := handle
  rw [value0,observe0 _ _ _ ptr0] at h0
  let m1 := writeAdvanced base 0 m0 .x14 (q.handle)
  have l1 : Live p s base m1 1 := l0.written .x14 _ rfl rfl
  have v1 : m1.regs.get? .x14 = some (q.handle) := read_written_same _ _ _ _ _ (by decide)
  have left1 : m1.regs.get? .x14 = some (q.handle) := v1
  have h1 := op1 b l1 left1
  let m2 := writeAdvanced base 1 m1 .x15 (q.handle <<< (32 : Nat))
  have l2 : Live p s base m2 2 := l1.written .x15 _ rfl rfl
  have v2 : m2.regs.get? .x15 = some (q.handle <<< (32 : Nat)) := read_written_same _ _ _ _ _ (by decide)
  have left2 : m2.regs.get? .x15 = some (q.handle <<< (32 : Nat)) := v2
  have h2 := op2 b l2 left2
  rw [Slot.RISCV64.high_shift_low] at h2
  let m3 := writeAdvanced base 2 m2 .x15 (low32 q.handle)
  have l3 : Live p s base m3 3 := l2.written .x15 _ rfl rfl
  have v3 : m3.regs.get? .x15 = some (low32 q.handle) := read_written_same _ _ _ _ _ (by decide)
  have ptr3 : m3.regs.get? .x10 = some (state) := by
    simp (disch := decide) only [m3,m2,m1,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,m0,b.statePointer]
  have h3 := field_prefix b l3.stable l3.image 3 l3.pc
    (ptr := state) (address := state + 1320#64) (.Regidx 16) (.Regidx 10) 1320 rfl rfl
    (loan := Borrowed.count) (aligned_at state 1320 8 (Or.inr (Or.inr rfl)) b.stateAligned (by decide) (by omega))
    (fun u regs => reg10 u _ (prep_read ptr3 regs (by decide))) .x16 rfl (by decide) put16
  have value3 : mappedBytes (p.view m3) (state + 1320#64) 8 = BitVec.ofNat 64 q.streams.count := count
  rw [value3,observe3 _ _ _ ptr3] at h3
  let m4 := writeAdvanced base 3 m3 .x16 (BitVec.ofNat 64 q.streams.count)
  have l4 : Live p s base m4 4 := l3.written .x16 _ rfl rfl
  have v4 : m4.regs.get? .x16 = some (BitVec.ofNat 64 q.streams.count) := read_written_same _ _ _ _ _ (by decide)
  have left4 : m4.regs.get? .x15 = some (low32 q.handle) := by
    simp (disch := decide) only [m4,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,v3]
  have right4 : m4.regs.get? .x16 = some (BitVec.ofNat 64 q.streams.count) := v4
  have h4 := test4 b l4 left4 right4
  by_cases same : ¬ (low32 q.handle < BitVec.ofNat 64 q.streams.count)
  · rw [if_neg same] at h4
    have miss : ¬inTable q := same
    have l : Live p s base (jumpAdvanced base 4 m4 (sitePC base 25)) 25 := l4.jumped
    obtain ⟨final,run,stable,status,mem⟩ := finish b 25 26 l 0 rfl rfl rfl (by decide) (by decide)
    have steps := h0.append (h1.append (h2.append (h3.append (h4))))
    refine ⟨final,?_,stable,status,?_⟩
    · simpa only [publicTrace,route,miss,if_true,if_false,List.append_nil,List.cons_append,List.nil_append] using steps _ _ run
    · simp [expected,hit,miss]
      exact mem
  rw [if_pos (Classical.byContradiction same)] at h4
  have good4 : inTable q := Classical.byContradiction same
  let m5 := fallthrough base 4 m4
  have l5 : Live p s base m5 5 := l4.fallen rfl
  have inside := good4
  obtain ⟨hd,kindAt,flagsAt⟩ := data inside
  have h5 := constant_prefix b l5.stable l5.image 5 l5.pc (.Regidx 16) .x16 (by decide)
    rfl 368 rfl put16
  rw [observe_quiet _ _ _ (by decide)] at h5
  let m6 := writeAdvanced base 5 m5 .x16 (368#64)
  have l6 : Live p s base m6 6 := l5.written .x16 _ rfl rfl
  have v6 : m6.regs.get? .x16 = some (368#64) := read_written_same _ _ _ _ _ (by decide)
  have left6 : m6.regs.get? .x15 = some (low32 q.handle) := by
    simp (disch := decide) only [m6,m5,m4,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,v3]
  have right6 : m6.regs.get? .x16 = some (368#64) := v6
  have h6 := op6 b l6 left6 right6
  let m7 := writeAdvanced base 6 m6 .x15 (low32 q.handle * 368#64)
  have l7 : Live p s base m7 7 := l6.written .x15 _ rfl rfl
  have v7 : m7.regs.get? .x15 = some (low32 q.handle * 368#64) := read_written_same _ _ _ _ _ (by decide)
  have ptr7 : m7.regs.get? .x10 = some (state) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,m0,b.statePointer]
  have h7 := field_prefix b l7.stable l7.image 7 l7.pc
    (ptr := state) (address := state + 1312#64) (.Regidx 16) (.Regidx 10) 1312 rfl rfl
    (loan := Borrowed.table) (aligned_at state 1312 8 (Or.inr (Or.inr rfl)) b.stateAligned (by decide) (by omega))
    (fun u regs => reg10 u _ (prep_read ptr7 regs (by decide))) .x16 rfl (by decide) put16
  have value7 : mappedBytes (p.view m7) (state + 1312#64) 8 = BitVec.ofNat 64 q.streams.start := table
  rw [value7,observe7 _ _ _ ptr7] at h7
  let m8 := writeAdvanced base 7 m7 .x16 (BitVec.ofNat 64 q.streams.start)
  have l8 : Live p s base m8 8 := l7.written .x16 _ rfl rfl
  have v8 : m8.regs.get? .x16 = some (BitVec.ofNat 64 q.streams.start) := read_written_same _ _ _ _ _ (by decide)
  have left8 : m8.regs.get? .x15 = some (low32 q.handle * 368#64) := by
    simp (disch := decide) only [m8,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,v7]
  have right8 : m8.regs.get? .x16 = some (BitVec.ofNat 64 q.streams.start) := v8
  have h8 := op8 b l8 left8 right8
  rw [location_eq_rev] at h8
  let m9 := writeAdvanced base 8 m8 .x15 (BitVec.ofNat 64 (slot q))
  have l9 : Live p s base m9 9 := l8.written .x15 _ rfl rfl
  have v9 : m9.regs.get? .x15 = some (BitVec.ofNat 64 (slot q)) := read_written_same _ _ _ _ _ (by decide)
  have left9 : m9.regs.get? .x10 = some (state) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,m1,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,m0,b.statePointer]
  have right9 : m9.regs.get? .x15 = some (BitVec.ofNat 64 (slot q)) := v9
  have h9 := op9 b l9 left9 right9
  let m10 := writeAdvanced base 9 m9 .x7 (record state q)
  have l10 : Live p s base m10 10 := l9.written .x7 _ rfl rfl
  have v10 : m10.regs.get? .x7 = some (record state q) := read_written_same _ _ _ _ _ (by decide)
  have ptr10 : m10.regs.get? .x7 = some (record state q) := v10
  have h10 := field_prefix b l10.stable l10.image 10 l10.pc
    (ptr := record state q) (address := record state q) (.Regidx 28) (.Regidx 7) 0 rfl (BitVec.add_zero _)
    (loan := Borrowed.header inside) (by simpa using recordAligned b inside 0 (by decide) (by decide))
    (fun u regs => reg7 u _ (prep_read ptr10 regs (by decide))) .x28 rfl (by decide) put28
  have value10 : mappedBytes (p.view m10) (record state q) 8 = header q := hd
  rw [value10,observe10 _ _ _ ptr10] at h10
  let m11 := writeAdvanced base 10 m10 .x28 (header q)
  have l11 : Live p s base m11 11 := l10.written .x28 _ rfl rfl
  have v11 : m11.regs.get? .x28 = some (header q) := read_written_same _ _ _ _ _ (by decide)
  have left11 : m11.regs.get? .x28 = some (header q) := v11
  have h11 := op11 b l11 left11
  let m12 := writeAdvanced base 11 m11 .x5 (header q <<< (32 : Nat))
  have l12 : Live p s base m12 12 := l11.written .x5 _ rfl rfl
  have v12 : m12.regs.get? .x5 = some (header q <<< (32 : Nat)) := read_written_same _ _ _ _ _ (by decide)
  have left12 : m12.regs.get? .x5 = some (header q <<< (32 : Nat)) := v12
  have h12 := op12 b l12 left12
  rw [Slot.RISCV64.high_shift_low] at h12
  let m13 := writeAdvanced base 12 m12 .x5 (low32 (header q))
  have l13 : Live p s base m13 13 := l12.written .x5 _ rfl rfl
  have v13 : m13.regs.get? .x5 = some (low32 (header q)) := read_written_same _ _ _ _ _ (by decide)
  have left13 : m13.regs.get? .x14 = some (q.handle) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,v1]
  have h13 := op13 b l13 left13
  let m14 := writeAdvanced base 13 m13 .x14 (high32 q.handle)
  have l14 : Live p s base m14 14 := l13.written .x14 _ rfl rfl
  have v14 : m14.regs.get? .x14 = some (high32 q.handle) := read_written_same _ _ _ _ _ (by decide)
  have left14 : m14.regs.get? .x5 = some (low32 (header q)) := by
    simp (disch := decide) only [m14,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,v13]
  have right14 : m14.regs.get? .x14 = some (high32 q.handle) := v14
  have h14 := test14 b l14 left14 right14
  by_cases same : low32 (header q) ≠ high32 q.handle
  · rw [if_pos same] at h14
    have miss : ¬matchesGeneration q := same
    have l : Live p s base (jumpAdvanced base 14 m14 (sitePC base 25)) 25 := l14.jumped
    obtain ⟨final,run,stable,status,mem⟩ := finish b 25 26 l 0 rfl rfl rfl (by decide) (by decide)
    have steps := h0.append (h1.append (h2.append (h3.append (h4.append (h5.append (h6.append (h7.append (h8.append (h9.append (h10.append (h11.append (h12.append (h13.append (h14))))))))))))))
    refine ⟨final,?_,stable,status,?_⟩
    · simpa only [publicTrace,route,good4,miss,if_true,if_false,List.append_nil,List.cons_append,List.nil_append] using steps _ _ run
    · simp [expected,hit,good4,miss]
      exact mem
  rw [if_neg same] at h14
  have good14 : matchesGeneration q := Classical.byContradiction same
  let m15 := fallthrough base 14 m14
  have l15 : Live p s base m15 15 := l14.fallen rfl
  have left15 : m15.regs.get? .x28 = some (header q) := by
    simp (disch := decide) only [m15,m14,m13,m12,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,v11]
  have h15 := op15 b l15 left15
  let m16 := writeAdvanced base 15 m15 .x28 (high32 (header q))
  have l16 : Live p s base m16 16 := l15.written .x28 _ rfl rfl
  have v16 : m16.regs.get? .x28 = some (high32 (header q)) := read_written_same _ _ _ _ _ (by decide)
  have left16 : m16.regs.get? .x28 = some (high32 (header q)) := v16
  have h16 := test16 b l16 left16
  by_cases same : high32 (header q) = 0#64
  · rw [if_pos same] at h16
    have miss : ¬live q := fun h => h same
    have l : Live p s base (jumpAdvanced base 16 m16 (sitePC base 25)) 25 := l16.jumped
    obtain ⟨final,run,stable,status,mem⟩ := finish b 25 26 l 0 rfl rfl rfl (by decide) (by decide)
    have steps := h0.append (h1.append (h2.append (h3.append (h4.append (h5.append (h6.append (h7.append (h8.append (h9.append (h10.append (h11.append (h12.append (h13.append (h14.append (h15.append (h16))))))))))))))))
    refine ⟨final,?_,stable,status,?_⟩
    · simpa only [publicTrace,route,good4,good14,miss,if_true,if_false,List.append_nil,List.cons_append,List.nil_append] using steps _ _ run
    · simp [expected,hit,good4,good14,miss]
      exact mem
  rw [if_neg same] at h16
  have good16 : live q := same
  let m17 := fallthrough base 16 m16
  have l17 : Live p s base m17 17 := l16.fallen rfl
  have ptr17 : m17.regs.get? .x7 = some (record state q) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,m11,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,v10]
  have h17 := field_prefix b l17.stable l17.image 17 l17.pc
    (ptr := record state q) (address := record state q + 32#64) (.Regidx 28) (.Regidx 7) 32 rfl rfl
    (loan := Borrowed.kind inside) (recordAligned b inside 32 (by decide) (by decide))
    (fun u regs => reg7 u _ (prep_read ptr17 regs (by decide))) .x28 rfl (by decide) put28
  have value17 : mappedBytes (p.view m17) (record state q + 32#64) 8 = kind q := kindAt
  rw [value17,observe17 _ _ _ ptr17] at h17
  let m18 := writeAdvanced base 17 m17 .x28 (kind q)
  have l18 : Live p s base m18 18 := l17.written .x28 _ rfl rfl
  have v18 : m18.regs.get? .x28 = some (kind q) := read_written_same _ _ _ _ _ (by decide)
  have h18 := constant_prefix b l18.stable l18.image 18 l18.pc (.Regidx 29) .x29 (by decide)
    rfl 3 rfl put29
  rw [observe_quiet _ _ _ (by decide)] at h18
  let m19 := writeAdvanced base 18 m18 .x29 (3#64)
  have l19 : Live p s base m19 19 := l18.written .x29 _ rfl rfl
  have v19 : m19.regs.get? .x29 = some (3#64) := read_written_same _ _ _ _ _ (by decide)
  have left19 : m19.regs.get? .x28 = some (kind q) := by
    simp (disch := decide) only [m19,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,v18]
  have right19 : m19.regs.get? .x29 = some (3#64) := v19
  have h19 := test19 b l19 left19 right19
  by_cases same : kind q ≠ 3#64
  · rw [if_pos same] at h19
    have miss : ¬app q := same
    have l : Live p s base (jumpAdvanced base 19 m19 (sitePC base 25)) 25 := l19.jumped
    obtain ⟨final,run,stable,status,mem⟩ := finish b 25 26 l 0 rfl rfl rfl (by decide) (by decide)
    have steps := h0.append (h1.append (h2.append (h3.append (h4.append (h5.append (h6.append (h7.append (h8.append (h9.append (h10.append (h11.append (h12.append (h13.append (h14.append (h15.append (h16.append (h17.append (h18.append (h19)))))))))))))))))))
    refine ⟨final,?_,stable,status,?_⟩
    · simpa only [publicTrace,route,good4,good14,good16,miss,if_true,if_false,List.append_nil,List.cons_append,List.nil_append] using steps _ _ run
    · simp [expected,hit,good4,good14,good16,miss]
      exact mem
  rw [if_neg same] at h19
  have good19 : app q := Classical.byContradiction same
  let m20 := fallthrough base 19 m19
  have l20 : Live p s base m20 20 := l19.fallen rfl
  have ptr20 : m20.regs.get? .x7 = some (record state q) := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,v10]
  have h20 := field_prefix b l20.stable l20.image 20 l20.pc
    (ptr := record state q) (address := record state q + 24#64) (.Regidx 28) (.Regidx 7) 24 rfl rfl
    (loan := Borrowed.flags inside) (recordAligned b inside 24 (by decide) (by decide))
    (fun u regs => reg7 u _ (prep_read ptr20 regs (by decide))) .x28 rfl (by decide) put28
  have value20 : mappedBytes (p.view m20) (record state q + 24#64) 8 = flags q := flagsAt
  rw [value20,observe20 _ _ _ ptr20] at h20
  let m21 := writeAdvanced base 20 m20 .x28 (flags q)
  have l21 : Live p s base m21 21 := l20.written .x28 _ rfl rfl
  have v21 : m21.regs.get? .x28 = some (flags q) := read_written_same _ _ _ _ _ (by decide)
  have left21 : m21.regs.get? .x28 = some (flags q) := v21
  have h21 := op21 b l21 left21
  let m22 := writeAdvanced base 21 m21 .x29 (flags q &&& 128#64)
  have l22 : Live p s base m22 22 := l21.written .x29 _ rfl rfl
  have v22 : m22.regs.get? .x29 = some (flags q &&& 128#64) := read_written_same _ _ _ _ _ (by decide)
  have left22 : m22.regs.get? .x29 = some (flags q &&& 128#64) := v22
  have h22 := test22 b l22 left22
  by_cases same : flags q &&& 128#64 = 0#64
  · rw [if_pos same] at h22
    have miss : ¬visible q := fun h => (testedReport _).mpr h same
    have l : Live p s base (jumpAdvanced base 22 m22 (sitePC base 25)) 25 := l22.jumped
    obtain ⟨final,run,stable,status,mem⟩ := finish b 25 26 l 0 rfl rfl rfl (by decide) (by decide)
    have steps := h0.append (h1.append (h2.append (h3.append (h4.append (h5.append (h6.append (h7.append (h8.append (h9.append (h10.append (h11.append (h12.append (h13.append (h14.append (h15.append (h16.append (h17.append (h18.append (h19.append (h20.append (h21.append (h22))))))))))))))))))))))
    refine ⟨final,?_,stable,status,?_⟩
    · simpa only [publicTrace,route,good4,good14,good16,good19,miss,if_true,if_false,List.append_nil,List.cons_append,List.nil_append] using steps _ _ run
    · simp [expected,hit,good4,good14,good16,good19,miss]
      exact mem
  rw [if_neg same] at h22
  have good22 : visible q := (testedReport _).mp same
  let m23 := fallthrough base 22 m22
  have l23 : Live p s base m23 23 := l22.fallen rfl
  have left23 : m23.regs.get? .x28 = some (flags q) := by
    simp (disch := decide) only [m23,m22,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,v21]
  have h23 := op23 b l23 left23
  let m24 := writeAdvanced base 23 m23 .x28 (pending q)
  have l24 : Live p s base m24 24 := l23.written .x28 _ rfl rfl
  have v24 : m24.regs.get? .x28 = some (pending q) := read_written_same _ _ _ _ _ (by decide)
  have ptr24 : m24.regs.get? .x7 = some (record state q) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,v10]
  have addr : record state q + 24#64 = out := by rw [b.target,if_pos inside]
  have h24 := store_prefix b 24 l24 (word := pending q) (ptr := record state q)
    (.Regidx 28) (.Regidx 7) 24 rfl addr
    (fun u regs => reg7 u _ (prep_read ptr24 regs (by decide)))
    (fun u regs => reg28 u _ (prep_read v24 regs (by decide)))
  rw [observe24 _ _ _ ptr24] at h24
  let m25 := stored 24 base (p.physical out) (pending q) m24
  have l25 : Live p s base m25 25 := l24.stored_next b _ rfl
  obtain ⟨final,run,stable,status,mem⟩ := finish b 25 26 l25 0 rfl rfl rfl (by decide) (by decide)
  have steps := h0.append (h1.append (h2.append (h3.append (h4.append (h5.append (h6.append (h7.append (h8.append (h9.append (h10.append (h11.append (h12.append (h13.append (h14.append (h15.append (h16.append (h17.append (h18.append (h19.append (h20.append (h21.append (h22.append (h23.append (h24))))))))))))))))))))))))
  refine ⟨final,?_,stable,status,?_⟩
  · simpa only [publicTrace,route,good4,good14,good16,good19,good22,if_true,List.cons_append,
      List.nil_append] using steps _ _ run
  · rw [expected,if_pos (show hit q from ⟨good4,good14,good16,good19,good22⟩)]
    exact mem.trans (stored_memory (p := p) (t := m24) (u := s) 24 base out (pending q) rfl)

end Libp2p.OnStreamClose.RISCV64
