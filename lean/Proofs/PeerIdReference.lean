import Reference.PeerId

namespace Libp2p.PeerId

open EthLib.Networking.Encoding

theorem key_bytes {q : Request} (v : Valid q) :
    publicKey q = [8, UInt8.ofNat q.kind, 18, UInt8.ofNat q.count] ++ q.bytes.map UInt8.ofBitVec := by
  have enc : Protobuf.encodeRecord ⟨1, .varint (UInt64.ofNat q.kind)⟩ = [8, UInt8.ofNat q.kind] := by
    unfold Request.kind
    split <;> decide +kernel
  have tag : Protobuf.encodeKey 2 2 = [18] := by decide +kernel
  have len : Varint.encode (UInt64.ofNat q.count) = [UInt8.ofNat q.count] := by
    rcases v.size with h|h <;> rw [h] <;> decide +kernel
  unfold publicKey
  rw [enc]
  simp only [Protobuf.encodeRecord, Protobuf.Value.wireType, Protobuf.encodeValue, ByteArray.size,
    List.size_toArray, List.length_map, tag]
  change _ ++ (_ ++ (Varint.encode (UInt64.ofNat q.count) ++ _)) = _
  rw [len]
  rfl

theorem contents {q : Request} (v : Valid q) :
    reference q = prefixBytes q ++ q.bytes := by
  have n : (publicKey q).length = q.count + 4 := by
    rw [key_bytes v]
    simp [Request.count]
  have len : Varint.encode (UInt64.ofNat (q.count + 4)) = [UInt8.ofNat (q.count + 4)] := by
    rcases v.size with h|h <;> rw [h] <;> decide +kernel
  unfold reference
  rw [n, len, key_bytes v, show Varint.encode 0 = [0] by decide +kernel]
  simp [prefixBytes, List.map_map, Function.comp_def, BitVec.ofNat_add]
  exact ⟨rfl,rfl,rfl⟩

theorem bounds {q : Request} (v : Valid q) :
    (reference q).length = q.total ∧ q.total ≤ 39 := by
  rw [contents v, List.length_append]
  have size := v.size
  simp only [Request.total, Request.width, Request.length, Request.count, prefixBytes,
    List.length_cons, List.length_nil]
  unfold Request.count at size
  omega

theorem kind_eq {q : Request} (v : Valid q) :
    BitVec.ofNat 64 q.count - 31#64 = BitVec.ofNat 64 q.kind := by
  unfold Request.kind
  rcases v.size with h|h <;> rw [h] <;> decide +kernel

theorem displacement_next (i : Nat) : displacement i + 1 = displacement (i+1) := by
  simp [displacement, BitVec.ofNat_add]

theorem displacement_ne {q : Request} (v : Valid q) {i : Nat} (hi : i < q.count) :
    displacement i ≠ BitVec.ofNat 64 q.count := by
  intro eq
  have s := v.size
  have h := congrArg BitVec.toNat eq
  simp only [displacement, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega : q.count < 2^64)] at h
  omega

theorem layout_eq {M : Type} (put : M → Word → Byte → M) (store : M → Word → Word → M)
    (dst : Word) {q : Request} (v : Valid q) (m : M) :
    layout put store dst q m = referenceLayout put store dst q m := by
  unfold referenceLayout
  rw [(bounds v).1, contents v]
  rfl

end Libp2p.PeerId
