import Proofs.PeerIdRISCV64Loop
namespace Libp2p.PeerId.RISCV64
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
      Live p s base t 17 ∧ Invariant p t query out q 0 ∧ t.mem = (header p s out q).mem := by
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
  have a8 : OutByte out (out + 8#64) := ⟨8,by decide,rfl⟩
  have h3 := byte_prefix b a8 3 l3 (word := 0#64) (ptr := out)
    (.Regidx 0) (.Regidx 12) 8 rfl rfl
    (fun u regs => reg12 u _ (prep_read ptr3 regs (by decide)))
    (fun _ _ => rfl)
  rw [observe3 _ _ _ ptr3] at h3
  let m4 := storedByte 3 base (p.physical (out + 8#64)) 0#8 m3
  have l4 : Live p s base m4 4 := l3.byte_next b a8 _ rfl
  have v4 : m4.regs.get? .x13 = some (BitVec.ofNat 64 q.count) := by
    simp (disch := decide) only [m4,storedByte,byte_regs,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put_other,count]
  have h4 := op4 b l4 v4
  rw [show BitVec.ofNat 64 q.count + 4#64 = BitVec.ofNat 64 (q.count+4) by rw [BitVec.ofNat_add]] at h4
  let m5 := writeAdvanced base 4 m4 .x14 (BitVec.ofNat 64 (q.count + 4))
  have l5 : Live p s base m5 5 := l4.written .x14 _ rfl rfl
  have ptr5 : m5.regs.get? .x12 = some out := by
    simp (disch := decide) only [m5,m4,storedByte,byte_regs,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put_other,ptr3]
  have v5 : m5.regs.get? .x14 = some (BitVec.ofNat 64 (q.count + 4)) := read_written_same _ _ _ _ _ (by decide)
  have a9 : OutByte out (out + 9#64) := ⟨9,by decide,rfl⟩
  have h5 := byte_prefix b a9 5 l5 (word := (BitVec.ofNat 64 (q.count + 4))) (ptr := out)
    (.Regidx 14) (.Regidx 12) 9 rfl rfl
    (fun u regs => reg12 u _ (prep_read ptr5 regs (by decide)))
    (fun u regs => reg14 u _ (prep_read v5 regs (by decide)))
  rw [observe5 _ _ _ ptr5, low] at h5
  let m6 := storedByte 5 base (p.physical (out + 9#64)) (BitVec.ofNat 8 (q.count + 4)) m5
  have l6 : Live p s base m6 6 := l5.byte_next b a9 _ rfl
  have h6 := constant_prefix b l6.stable l6.image 6 l6.pc (.Regidx 16) .x16 (by decide)
    rfl 8 rfl put16
  rw [observe_quiet _ _ _ (by decide)] at h6
  let m7 := writeAdvanced base 6 m6 .x16 8#64
  have l7 : Live p s base m7 7 := l6.written .x16 _ rfl rfl
  have ptr7 : m7.regs.get? .x12 = some out := by
    simp (disch := decide) only [m7,m6,m5,m4,storedByte,byte_regs,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put_other,ptr3]
  have v7 : m7.regs.get? .x16 = some 8#64 := read_written_same _ _ _ _ _ (by decide)
  have a10 : OutByte out (out + 10#64) := ⟨10,by decide,rfl⟩
  have h7 := byte_prefix b a10 7 l7 (word := 8#64) (ptr := out)
    (.Regidx 16) (.Regidx 12) 10 rfl rfl
    (fun u regs => reg12 u _ (prep_read ptr7 regs (by decide)))
    (fun u regs => reg16 u _ (prep_read v7 regs (by decide)))
  rw [observe7 _ _ _ ptr7] at h7
  let m8 := storedByte 7 base (p.physical (out + 10#64)) 8#8 m7
  have l8 : Live p s base m8 8 := l7.byte_next b a10 _ rfl
  have v8 : m8.regs.get? .x13 = some (BitVec.ofNat 64 q.count) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,storedByte,byte_regs,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put_other,count]
  have h8 := op8 b l8 v8
  rw [← BitVec.sub_eq_add_neg, kind_eq b.valid] at h8
  let m9 := writeAdvanced base 8 m8 .x14 (BitVec.ofNat 64 q.kind)
  have l9 : Live p s base m9 9 := l8.written .x14 _ rfl rfl
  have ptr9 : m9.regs.get? .x12 = some out := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,storedByte,byte_regs,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put_other,ptr3]
  have v9 : m9.regs.get? .x14 = some (BitVec.ofNat 64 q.kind) := read_written_same _ _ _ _ _ (by decide)
  have a11 : OutByte out (out + 11#64) := ⟨11,by decide,rfl⟩
  have h9 := byte_prefix b a11 9 l9 (word := (BitVec.ofNat 64 q.kind)) (ptr := out)
    (.Regidx 14) (.Regidx 12) 11 rfl rfl
    (fun u regs => reg12 u _ (prep_read ptr9 regs (by decide)))
    (fun u regs => reg14 u _ (prep_read v9 regs (by decide)))
  rw [observe9 _ _ _ ptr9, low] at h9
  let m10 := storedByte 9 base (p.physical (out + 11#64)) (BitVec.ofNat 8 q.kind) m9
  have l10 : Live p s base m10 10 := l9.byte_next b a11 _ rfl
  have h10 := constant_prefix b l10.stable l10.image 10 l10.pc (.Regidx 16) .x16 (by decide)
    rfl 18 rfl put16
  rw [observe_quiet _ _ _ (by decide)] at h10
  let m11 := writeAdvanced base 10 m10 .x16 18#64
  have l11 : Live p s base m11 11 := l10.written .x16 _ rfl rfl
  have ptr11 : m11.regs.get? .x12 = some out := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,m4,storedByte,byte_regs,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put_other,ptr3]
  have v11 : m11.regs.get? .x16 = some 18#64 := read_written_same _ _ _ _ _ (by decide)
  have a12 : OutByte out (out + 12#64) := ⟨12,by decide,rfl⟩
  have h11 := byte_prefix b a12 11 l11 (word := 18#64) (ptr := out)
    (.Regidx 16) (.Regidx 12) 12 rfl rfl
    (fun u regs => reg12 u _ (prep_read ptr11 regs (by decide)))
    (fun u regs => reg16 u _ (prep_read v11 regs (by decide)))
  rw [observe11 _ _ _ ptr11] at h11
  let m12 := storedByte 11 base (p.physical (out + 12#64)) 18#8 m11
  have l12 : Live p s base m12 12 := l11.byte_next b a12 _ rfl
  have ptr12 : m12.regs.get? .x12 = some out := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,storedByte,byte_regs,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put_other,ptr3]
  have v12 : m12.regs.get? .x13 = some (BitVec.ofNat 64 q.count) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,storedByte,byte_regs,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put_other,count]
  have a13 : OutByte out (out + 13#64) := ⟨13,by decide,rfl⟩
  have h12 := byte_prefix b a13 12 l12 (word := (BitVec.ofNat 64 q.count)) (ptr := out)
    (.Regidx 13) (.Regidx 12) 13 rfl rfl
    (fun u regs => reg12 u _ (prep_read ptr12 regs (by decide)))
    (fun u regs => reg13 u _ (prep_read v12 regs (by decide)))
  rw [observe12 _ _ _ ptr12, low] at h12
  let m13 := storedByte 12 base (p.physical (out + 13#64)) (BitVec.ofNat 8 q.count) m12
  have l13 : Live p s base m13 13 := l12.byte_next b a13 _ rfl
  have v13 : m13.regs.get? .x13 = some (BitVec.ofNat 64 q.count) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,storedByte,byte_regs,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put_other,count]
  have h13 := op13 b l13 v13
  rw [show BitVec.ofNat 64 q.count + 6#64 = BitVec.ofNat 64 q.total by
    simp [Request.total, Request.width, Request.length, BitVec.ofNat_add]] at h13
  let m14 := writeAdvanced base 13 m13 .x14 (BitVec.ofNat 64 q.total)
  have l14 : Live p s base m14 14 := l13.written .x14 _ rfl rfl
  have ptr14 : m14.regs.get? .x12 = some out := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,storedByte,byte_regs,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put_other,ptr3]
  have v14 : m14.regs.get? .x14 = some (BitVec.ofNat 64 q.total) := read_written_same _ _ _ _ _ (by decide)
  have h14 := store_prefix b 14 l14 (word := (BitVec.ofNat 64 q.total)) (ptr := out)
    (.Regidx 14) (.Regidx 12) 0 rfl (BitVec.add_zero _)
    (fun u regs => reg12 u _ (prep_read ptr14 regs (by decide)))
    (fun u regs => reg14 u _ (prep_read v14 regs (by decide)))
  rw [observe14 _ _ _ ptr14] at h14
  let m15 := stored 14 base (p.physical out) (BitVec.ofNat 64 q.total) m14
  have l15 : Live p s base m15 15 := l14.stored_next b _ rfl
  have ptr15 : m15.regs.get? .x12 = some out := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,storedByte,byte_regs,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put_other,ptr3]
  have h15 := op15 b l15 ptr15
  let m16 := writeAdvanced base 15 m15 .x15 (out + 14#64)
  have l16 : Live p s base m16 16 := l15.written .x15 _ rfl rfl
  have h16 := constant_prefix b l16.stable l16.image 16 l16.pc (.Regidx 12) .x12 (by decide)
    rfl 0 rfl put12
  rw [observe_quiet _ _ _ (by decide)] at h16
  let m17 := writeAdvanced base 16 m16 .x12 0#64
  have l17 : Live p s base m17 17 := l16.written .x12 _ rfl rfl
  have init : Payload p s query q := b.payloadWord
  have body : Payload p (header p s out q) query q := by
    apply Payload.storeWord _ b
    exact init.storeByte b a8 0#8
      |>.storeByte b a9 (BitVec.ofNat 8 (q.count + 4))
      |>.storeByte b a10 8#8
      |>.storeByte b a11 (BitVec.ofNat 8 q.kind)
      |>.storeByte b a12 18#8
      |>.storeByte b a13 (BitVec.ofNat 8 q.count)
  have mem : m17.mem = (header p s out q).mem := by
    unfold header
    exact stored_memory (p := p) (t := m14) 14 base out _ rfl
  have ptr : dest out q = out + 14#64 := rfl
  refine ⟨m17, h0.append (h1.append (h2.append (h3.append (h4.append (h5.append (h6.append (h7.append (h8.append (h9.append (h10.append (h11.append (h12.append (h13.append (h14.append (h15.append (h16)))))))))))))))),
    l17, ⟨body.transfer mem, ?_, ?_, ?_, ?_⟩, mem⟩
  all_goals simp (disch := decide) only [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,m0,
    writeAdvanced,storedByte,byte_regs,stored,patch_regs,finishAt,prepared,read_put_other,
    read_put,ptr,displacement,BitVec.add_assoc]
  all_goals rfl

end Libp2p.PeerId.RISCV64
