import Proofs.KeyProtoRISCV64Loop
namespace Libp2p.KeyProto.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

open Libp2p.ShellAddress.RISCV64 (aligned_at)

def header (p : Placement) (s : Machine) (out : Address) (q : Request) :=
  store p (writeHeader (writeByte p) out (prefixBytes q) s) out (BitVec.ofNat 64 q.total)

theorem setup {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) :
    ∃ t, Prefix p base stop state query out q s (headerTrace base state out q) t ∧
      Live p s base t 14 ∧ Invariant p t query out q 0 ∧ t.mem = (header p s out q).mem := by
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
  have low (n : Nat) : (BitVec.ofNat 64 n).truncate 8 = BitVec.ofNat 8 n := by
    simp [BitVec.truncate_eq_setWidth]
  have ptr3 : m3.regs.get? .x12 = some out := by
    simp (disch := decide) only [m3,m2,m1,m0,writeAdvanced,finishAt,prepared,read_put_other,b.outPointer]
  have h3 := constant_prefix b l3.stable l3.image 3 l3.pc (.Regidx 16) .x16 (by decide)
    rfl 8 rfl put16
  rw [observe_quiet _ _ _ (by decide)] at h3
  let m4 := writeAdvanced base 3 m3 .x16 8#64
  have l4 : Live p s base m4 4 := l3.written .x16 _ rfl rfl
  have ptr4 : m4.regs.get? .x12 = some out := by
    simp (disch := decide) only [m4,storedByte,byte_regs,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put_other,ptr3]
  have v4 : m4.regs.get? .x16 = some 8#64 := read_written_same _ _ _ _ _ (by decide)
  have a8 : OutByte out (out + 8#64) := ⟨8,by decide,rfl⟩
  have h4 := byte_prefix b a8 4 l4 (word := 8#64) (ptr := out)
    (.Regidx 16) (.Regidx 12) 8 rfl rfl
    (fun u regs => reg12 u _ (prep_read ptr4 regs (by decide)))
    (fun u regs => reg16 u _ (prep_read v4 regs (by decide)))
  rw [observe4 _ _ _ ptr4] at h4
  let m5 := storedByte 4 base (p.physical (out + 8#64)) 8#8 m4
  have l5 : Live p s base m5 5 := l4.byte_next b a8 _ rfl
  have v5 : m5.regs.get? .x13 = some (BitVec.ofNat 64 q.count) := by
    simp (disch := decide) only [m5,m4,storedByte,byte_regs,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put_other,count]
  have h5 := op5 b l5 v5
  rw [← BitVec.sub_eq_add_neg, kind_eq b.valid] at h5
  let m6 := writeAdvanced base 5 m5 .x14 (BitVec.ofNat 64 q.kind)
  have l6 : Live p s base m6 6 := l5.written .x14 _ rfl rfl
  have ptr6 : m6.regs.get? .x12 = some out := by
    simp (disch := decide) only [m6,m5,m4,storedByte,byte_regs,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put_other,ptr3]
  have v6 : m6.regs.get? .x14 = some (BitVec.ofNat 64 q.kind) := read_written_same _ _ _ _ _ (by decide)
  have a9 : OutByte out (out + 9#64) := ⟨9,by decide,rfl⟩
  have h6 := byte_prefix b a9 6 l6 (word := (BitVec.ofNat 64 q.kind)) (ptr := out)
    (.Regidx 14) (.Regidx 12) 9 rfl rfl
    (fun u regs => reg12 u _ (prep_read ptr6 regs (by decide)))
    (fun u regs => reg14 u _ (prep_read v6 regs (by decide)))
  rw [observe6 _ _ _ ptr6, low] at h6
  let m7 := storedByte 6 base (p.physical (out + 9#64)) (BitVec.ofNat 8 q.kind) m6
  have l7 : Live p s base m7 7 := l6.byte_next b a9 _ rfl
  have h7 := constant_prefix b l7.stable l7.image 7 l7.pc (.Regidx 16) .x16 (by decide)
    rfl 18 rfl put16
  rw [observe_quiet _ _ _ (by decide)] at h7
  let m8 := writeAdvanced base 7 m7 .x16 18#64
  have l8 : Live p s base m8 8 := l7.written .x16 _ rfl rfl
  have ptr8 : m8.regs.get? .x12 = some out := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,storedByte,byte_regs,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put_other,ptr3]
  have v8 : m8.regs.get? .x16 = some 18#64 := read_written_same _ _ _ _ _ (by decide)
  have a10 : OutByte out (out + 10#64) := ⟨10,by decide,rfl⟩
  have h8 := byte_prefix b a10 8 l8 (word := 18#64) (ptr := out)
    (.Regidx 16) (.Regidx 12) 10 rfl rfl
    (fun u regs => reg12 u _ (prep_read ptr8 regs (by decide)))
    (fun u regs => reg16 u _ (prep_read v8 regs (by decide)))
  rw [observe8 _ _ _ ptr8] at h8
  let m9 := storedByte 8 base (p.physical (out + 10#64)) 18#8 m8
  have l9 : Live p s base m9 9 := l8.byte_next b a10 _ rfl
  have ptr9 : m9.regs.get? .x12 = some out := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,storedByte,byte_regs,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put_other,ptr3]
  have v9 : m9.regs.get? .x13 = some (BitVec.ofNat 64 q.count) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,storedByte,byte_regs,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put_other,count]
  have a11 : OutByte out (out + 11#64) := ⟨11,by decide,rfl⟩
  have h9 := byte_prefix b a11 9 l9 (word := (BitVec.ofNat 64 q.count)) (ptr := out)
    (.Regidx 13) (.Regidx 12) 11 rfl rfl
    (fun u regs => reg12 u _ (prep_read ptr9 regs (by decide)))
    (fun u regs => reg13 u _ (prep_read v9 regs (by decide)))
  rw [observe9 _ _ _ ptr9, low] at h9
  let m10 := storedByte 9 base (p.physical (out + 11#64)) (BitVec.ofNat 8 q.count) m9
  have l10 : Live p s base m10 10 := l9.byte_next b a11 _ rfl
  have v10 : m10.regs.get? .x13 = some (BitVec.ofNat 64 q.count) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,storedByte,byte_regs,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put_other,count]
  have h10 := op10 b l10 v10
  rw [show BitVec.ofNat 64 q.count + 4#64 = BitVec.ofNat 64 q.total by
    simp [Request.total, Request.width, Request.length, BitVec.ofNat_add]] at h10
  let m11 := writeAdvanced base 10 m10 .x14 (BitVec.ofNat 64 q.total)
  have l11 : Live p s base m11 11 := l10.written .x14 _ rfl rfl
  have ptr11 : m11.regs.get? .x12 = some out := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,m4,storedByte,byte_regs,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put_other,ptr3]
  have v11 : m11.regs.get? .x14 = some (BitVec.ofNat 64 q.total) := read_written_same _ _ _ _ _ (by decide)
  have h11 := store_prefix b 11 l11 (word := (BitVec.ofNat 64 q.total)) (ptr := out)
    (.Regidx 14) (.Regidx 12) 0 rfl (BitVec.add_zero _)
    (fun u regs => reg12 u _ (prep_read ptr11 regs (by decide)))
    (fun u regs => reg14 u _ (prep_read v11 regs (by decide)))
  rw [observe11 _ _ _ ptr11] at h11
  let m12 := stored 11 base (p.physical out) (BitVec.ofNat 64 q.total) m11
  have l12 : Live p s base m12 12 := l11.stored_next b _ rfl
  have ptr12 : m12.regs.get? .x12 = some out := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,storedByte,byte_regs,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put_other,ptr3]
  have h12 := op12 b l12 ptr12
  let m13 := writeAdvanced base 12 m12 .x15 (out + 12#64)
  have l13 : Live p s base m13 13 := l12.written .x15 _ rfl rfl
  have h13 := constant_prefix b l13.stable l13.image 13 l13.pc (.Regidx 12) .x12 (by decide)
    rfl 0 rfl put12
  rw [observe_quiet _ _ _ (by decide)] at h13
  let m14 := writeAdvanced base 13 m13 .x12 0#64
  have l14 : Live p s base m14 14 := l13.written .x12 _ rfl rfl
  have init : Payload p s query q := b.payloadWord
  have body : Payload p (header p s out q) query q := by
    apply Payload.storeWord _ b
    exact init.storeByte b a8 8#8
      |>.storeByte b a9 (BitVec.ofNat 8 q.kind)
      |>.storeByte b a10 18#8
      |>.storeByte b a11 (BitVec.ofNat 8 q.count)
  have mem : m14.mem = (header p s out q).mem := by
    unfold header
    exact stored_memory (p := p) (t := m11) 11 base out _ rfl
  have ptr : dest out q = out + 12#64 := rfl
  refine ⟨m14, h0.append (h1.append (h2.append (h3.append (h4.append (h5.append (h6.append (h7.append (h8.append (h9.append (h10.append (h11.append (h12.append (h13))))))))))))),
    l14, ⟨body.transfer mem, ?_, ?_, ?_, ?_⟩, mem⟩
  all_goals simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,m0,
    writeAdvanced,storedByte,byte_regs,stored,patch_regs,finishAt,prepared,read_put_other,
    read_put,ptr,displacement,BitVec.add_assoc]
  all_goals rfl

end Libp2p.KeyProto.RISCV64
