import Proofs.MsProtoPutRISCV64Loop
namespace Libp2p.MsProtoPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

open Libp2p.ShellAddress.RISCV64 (aligned_at)

def first (p : Placement) (s : Machine) (out : Address) (q : Request) :=
  writeByte p s (out + 8) (BitVec.ofNat 8 q.length)

def headBytes (p : Placement) (s : Machine) (out : Address) (q : Request) :=
  if q.short then first p s out q else writeByte p (first p s out q) (out + 9) 1

def header (p : Placement) (s : Machine) (out : Address) (q : Request) :=
  store p (headBytes p s out q) out (BitVec.ofNat 64 q.total)

theorem setup {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) :
    ∃ t, Prefix p base stop state query out q s (headerTrace base state out q) t ∧
      Live p s base t 15 ∧ Invariant p t query out q 0 ∧ t.mem = (header p s out q).mem := by
  let m0 := s
  have l0 : Live p s base m0 0 :=
    ⟨Stable.refl p s, b.image, by simpa [m0, sitePC, siteAt, sites] using b.pc⟩
  have ptr0 : m0.regs.get? .x10 = some state := by
    simp (disch := decide) only [m0,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, b.statePointer, b.queryPointer]
  let m1 := writeAdvanced base 0 m0 .x13 (BitVec.ofNat 64 q.count)
  have l1 : Live p s base m1 1 := l0.written .x13 _ rfl rfl
  have h0 := field_prefix b l0.stable l0.image 0 l0.pc
    (ptr := state) (address := state) (.Regidx 13) (.Regidx 10) 0 rfl (BitVec.add_zero _)
    (loan := Borrowed.count) b.stateAligned
    (fun u regs => reg10 u _ (prep_read ptr0 regs (by decide))) .x13 rfl (by decide) put13
  have value0 : mappedBytes (p.view m0) (state) 8 = BitVec.ofNat 64 q.count := b.countWord
  rw [value0, observe0 _ _ _ ptr0] at h0
  have ptr1 : m1.regs.get? .x10 = some state := by
    simp (disch := decide) only [m1, m0,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, b.statePointer, b.queryPointer]
  let m2 := writeAdvanced base 1 m1 .x14 (BitVec.ofNat 64 q.offset)
  have l2 : Live p s base m2 2 := l1.written .x14 _ rfl rfl
  have h1 := field_prefix b l1.stable l1.image 1 l1.pc
    (ptr := state) (address := state + 8#64) (.Regidx 14) (.Regidx 10) 8 rfl rfl
    (loan := Borrowed.offset) (aligned_at state 8 8 (Or.inr (Or.inr rfl)) b.stateAligned (by decide)
      (by have span : state.toNat + 16 ≤ 2^64 := b.stateExtent; omega))
    (fun u regs => reg10 u _ (prep_read ptr1 regs (by decide))) .x14 rfl (by decide) put14
  have value1 : mappedBytes (p.view m1) (state + 8#64) 8 = BitVec.ofNat 64 q.offset := b.offsetWord
  rw [value1, observe1 _ _ _ ptr1] at h1
  have src : m2.regs.get? .x11 = some query := by
    simp (disch := decide) only [m2,m1,m0,writeAdvanced,finishAt,prepared,read_put_other,b.queryPointer]
  have off : m2.regs.get? .x14 = some (BitVec.ofNat 64 q.offset) := read_written_same _ _ _ _ _ (by decide)
  have h2 := op2 b l2 src off
  let m3 := writeAdvanced base 2 m2 .x11 (source query q)
  have l3 : Live p s base m3 3 := l2.written .x11 _ rfl rfl
  have count : m3.regs.get? .x13 = some (BitVec.ofNat 64 q.count) := by
    simp (disch := decide) only [m3,m2,m1,writeAdvanced,finishAt,prepared,read_put_other,read_put]
  have h3 := op3 b l3 count
  rw [length_word] at h3
  let m4 := writeAdvanced base 3 m3 .x14 (BitVec.ofNat 64 q.length)
  have l4 : Live p s base m4 4 := l3.written .x14 _ rfl rfl
  have ptr4 : m4.regs.get? .x12 = some out := by
    simp (disch := decide) only [m4,m3,m2,m1,m0,writeAdvanced,finishAt,prepared,read_put_other,b.outPointer]
  have v4 : m4.regs.get? .x14 = some (BitVec.ofNat 64 q.length) := read_written_same _ _ _ _ _ (by decide)
  have a8 : OutByte out (out + 8#64) := ⟨8,by decide,rfl⟩
  have a9 : OutByte out (out + 9#64) := ⟨9,by decide,rfl⟩
  have h4 := byte_prefix b a8 4 l4 (word := BitVec.ofNat 64 q.length) (ptr := out)
    (.Regidx 14) (.Regidx 12) 8 rfl rfl
    (fun u regs => reg12 u _ (prep_read ptr4 regs (by decide)))
    (fun u regs => reg14 u _ (prep_read v4 regs (by decide)))
  rw [observe4 _ _ _ ptr4] at h4
  have low : (BitVec.ofNat 64 q.length).truncate 8 = BitVec.ofNat 8 q.length := by
    simp [BitVec.truncate_eq_setWidth, Request.length]
  rw [low] at h4
  let m5 := storedByte 4 base (p.physical (out + 8#64)) (BitVec.ofNat 8 q.length) m4
  have l5 : Live p s base m5 5 := l4.byte_next b a8 _ rfl
  have ptr5 : m5.regs.get? .x12 = some out := by
    simp (disch := decide) only [m5,storedByte,byte_regs,prepared,read_put_other,ptr4]
  have h5 := op5 b l5 ptr5
  let m6 := writeAdvanced base 5 m5 .x15 (out + 9#64)
  have l6 : Live p s base m6 6 := l5.written .x15 _ rfl rfl
  have h6 := constant_prefix b l6.stable l6.image 6 l6.pc (.Regidx 16) .x16 (by decide)
    rfl 128 rfl put16
  rw [observe_quiet _ _ _ (by decide)] at h6
  let m7 := writeAdvanced base 6 m6 .x16 128#64
  have l7 : Live p s base m7 7 := l6.written .x16 _ rfl rfl
  have val : m7.regs.get? .x14 = some (BitVec.ofNat 64 q.length) := by
    simp (disch := decide) only [m7,m6,m5,writeAdvanced,storedByte,byte_regs,finishAt,prepared,
      read_put_other,v4,Request.length]
  have limit : m7.regs.get? .x16 = some 128#64 := read_written_same _ _ _ _ _ (by decide)
  have target : sitePC base 7 + sign_extend (m := 64) (14#13) = sitePC base 12 := by
    change base + 22#64 + 14#64 = base + 36#64
    rw [BitVec.add_assoc]; rfl
  have h7 := below_prefix b l7.stable l7.image 7 l7.pc (.Regidx 14) (.Regidx 16)
    (BitVec.ofNat 64 q.length) 128#64 14 rfl
    (fun u regs => reg14 u _ (prep_read val regs (by decide)))
    (fun u regs => reg16 u _ (prep_read limit regs (by decide)))
    target (evenOffset base 36 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h7
  have below : (BitVec.ofNat 64 q.length).toNat < (128#64).toNat ↔ q.short := short_test b.valid
  have init : Payload p s query q := b.payloadWord
  have one : Payload p (first p s out q) query q :=
    init.storeByte b a8 (BitVec.ofNat 8 q.length)
  have body : Payload p (header p s out q) query q := by
    apply Payload.storeWord _ b
    unfold headBytes
    split
    · exact one
    · exact one.storeByte b a9 1
  unfold headerTrace
  by_cases h : q.short
  · rw [if_pos h]
    rw [if_pos (below.mpr h)] at h7
    let m12 := jumpAdvanced base 7 m7 (sitePC base 12)
    have l12 : Live p s base m12 12 := l7.jumped
    have val12 : m12.regs.get? .x14 = some (BitVec.ofNat 64 q.length) := by
      simp (disch := decide) only [m12,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put_other,read_put,val]
    have h12 := op12 b l12 val12
    have size : (BitVec.ofNat 64 q.length) + 1#64 = BitVec.ofNat 64 q.total := by
      rw [total_short h]
      rfl

    rw [size] at h12
    let m13 := writeAdvanced base 12 m12 .x14 (BitVec.ofNat 64 q.total)
    have l13 : Live p s base m13 13 := l12.written .x14 _ rfl rfl
    have val13 : m13.regs.get? .x14 = some (BitVec.ofNat 64 q.total) := read_written_same _ _ _ _ _ (by decide)
    have ptr13 : m13.regs.get? .x12 = some out := by
      simp (disch := decide) only [m13,m12,m7,m6,m5,m4,m3,m2,m1,m0,jumpAdvanced,fallthrough,writeAdvanced,storedByte,
        byte_regs,finishAt,prepared,read_put_other,b.outPointer]
    have h13 := store_prefix b 13 l13 (word := BitVec.ofNat 64 q.total) (ptr := out)
      (.Regidx 14) (.Regidx 12) 0 rfl (BitVec.add_zero _)
      (fun u regs => reg12 u _ (prep_read ptr13 regs (by decide)))
      (fun u regs => reg14 u _ (prep_read val13 regs (by decide)))
    rw [observe13 _ _ _ ptr13] at h13
    let m14 := stored 13 base (p.physical out) (BitVec.ofNat 64 q.total) m13
    have l14 : Live p s base m14 14 := l13.stored_next b _ rfl
    have h14 := constant_prefix b l14.stable l14.image 14 l14.pc (.Regidx 12) .x12 (by decide)
      rfl 0 rfl put12
    rw [observe_quiet _ _ _ (by decide)] at h14
    let m15 := writeAdvanced base 14 m14 .x12 0#64
    have l15 : Live p s base m15 15 := l14.written .x12 _ rfl rfl
    have mem : m15.mem = (header p s out q).mem := by
      rw [header,headBytes,if_pos h]
      exact stored_memory (p := p) (t := m13) 13 base out _ rfl
    have ptr : dest out q = out + 9#64 := by simp [dest,Request.width,h]
    refine ⟨m15, h0.append (h1.append (h2.append (h3.append (h4.append (h5.append (h6.append (h7.append (h12.append (h13.append (h14)))))))))), l15, ⟨body.transfer mem, ?_, ?_, ?_, ?_⟩, mem⟩
    all_goals simp (disch := decide) only [m15,m14,m13,m12,m7,m6,m5,m4,m3,m2,m1,m0,jumpAdvanced,fallthrough,writeAdvanced,storedByte,
      byte_regs,stored,patch_regs,finishAt,prepared,read_put_other,read_put,ptr,displacement,BitVec.add_assoc]
    all_goals rfl
  · rw [if_neg h]
    rw [if_neg (fun e => h (below.mp e))] at h7
    let m8 := fallthrough base 7 m7
    have l8 : Live p s base m8 8 := l7.fallen rfl
    have h8 := constant_prefix b l8.stable l8.image 8 l8.pc (.Regidx 16) .x16 (by decide)
      rfl 1 rfl put16
    rw [observe_quiet _ _ _ (by decide)] at h8
    let m9 := writeAdvanced base 8 m8 .x16 1#64
    have l9 : Live p s base m9 9 := l8.written .x16 _ rfl rfl
    have val9 : m9.regs.get? .x16 = some 1#64 := read_written_same _ _ _ _ _ (by decide)
    have ptr9 : m9.regs.get? .x15 = some (out + 9#64) := by
      simp (disch := decide) only [m9,m8,m7,m6,writeAdvanced,fallthrough,finishAt,prepared,read_put_other,read_put]
    have h9 := byte_prefix b a9 9 l9 (word := 1#64) (ptr := out + 9#64)
      (.Regidx 16) (.Regidx 15) 0 rfl (BitVec.add_zero _)
      (fun u regs => reg15 u _ (prep_read ptr9 regs (by decide)))
      (fun u regs => reg16 u _ (prep_read val9 regs (by decide)))
    rw [observe9 _ _ _ ptr9] at h9
    let m10 := storedByte 9 base (p.physical (out + 9#64)) 1 m9
    have l10 : Live p s base m10 10 := l9.byte_next b a9 _ rfl
    have ptr10 : m10.regs.get? .x15 = some (out + 9#64) := by
      simp (disch := decide) only [m10,storedByte,byte_regs,prepared,read_put_other,ptr9]
    have h10 := op10 b l10 ptr10
    let m11 := writeAdvanced base 10 m10 .x15 (out + 9#64 + 1#64)
    have l11 : Live p s base m11 11 := l10.written .x15 _ rfl rfl
    have val11 : m11.regs.get? .x14 = some (BitVec.ofNat 64 q.length) := by
      simp (disch := decide) only [m11,m10,m9,m8,writeAdvanced,storedByte,byte_regs,fallthrough,
        finishAt,prepared,read_put_other,val]
    have h11 := op11 b l11 val11
    let m12 := writeAdvanced base 11 m11 .x14 (BitVec.ofNat 64 q.length + 1#64)
    have l12 : Live p s base m12 12 := l11.written .x14 _ rfl rfl
    have val12 : m12.regs.get? .x14 = some (BitVec.ofNat 64 q.length + 1#64) := by
      simp (disch := decide) only [m12,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put_other,read_put,val]
    have h12 := op12 b l12 val12
    have size : (BitVec.ofNat 64 q.length + 1#64) + 1#64 = BitVec.ofNat 64 q.total := by
      rw [total_long h, BitVec.add_assoc]
      rfl
    rw [size] at h12
    let m13 := writeAdvanced base 12 m12 .x14 (BitVec.ofNat 64 q.total)
    have l13 : Live p s base m13 13 := l12.written .x14 _ rfl rfl
    have val13 : m13.regs.get? .x14 = some (BitVec.ofNat 64 q.total) := read_written_same _ _ _ _ _ (by decide)
    have ptr13 : m13.regs.get? .x12 = some out := by
      simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,m0,jumpAdvanced,fallthrough,writeAdvanced,storedByte,
        byte_regs,finishAt,prepared,read_put_other,b.outPointer]
    have h13 := store_prefix b 13 l13 (word := BitVec.ofNat 64 q.total) (ptr := out)
      (.Regidx 14) (.Regidx 12) 0 rfl (BitVec.add_zero _)
      (fun u regs => reg12 u _ (prep_read ptr13 regs (by decide)))
      (fun u regs => reg14 u _ (prep_read val13 regs (by decide)))
    rw [observe13 _ _ _ ptr13] at h13
    let m14 := stored 13 base (p.physical out) (BitVec.ofNat 64 q.total) m13
    have l14 : Live p s base m14 14 := l13.stored_next b _ rfl
    have h14 := constant_prefix b l14.stable l14.image 14 l14.pc (.Regidx 12) .x12 (by decide)
      rfl 0 rfl put12
    rw [observe_quiet _ _ _ (by decide)] at h14
    let m15 := writeAdvanced base 14 m14 .x12 0#64
    have l15 : Live p s base m15 15 := l14.written .x12 _ rfl rfl
    have mem : m15.mem = (header p s out q).mem := by
      rw [header,headBytes,if_neg h]
      exact stored_memory (p := p) (t := m13) 13 base out _ rfl
    have ptr : dest out q = out + 10#64 := by simp [dest,Request.width,h]
    refine ⟨m15, h0.append (h1.append (h2.append (h3.append (h4.append (h5.append (h6.append (h7.append (h8.append (h9.append (h10.append (h11.append (h12.append (h13.append (h14)))))))))))))), l15, ⟨body.transfer mem, ?_, ?_, ?_, ?_⟩, mem⟩
    all_goals simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,m0,jumpAdvanced,fallthrough,writeAdvanced,storedByte,
      byte_regs,stored,patch_regs,finishAt,prepared,read_put_other,read_put,ptr,displacement,BitVec.add_assoc]
    all_goals rfl

end Libp2p.MsProtoPut.RISCV64
