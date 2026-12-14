import Reference.MsProtoPut

namespace Libp2p.MsProtoPut

def prefixBytes (n : Nat) : List Byte :=
  if n < 128 then [BitVec.ofNat 8 n] else [BitVec.ofNat 8 n, 1]

set_option maxHeartbeats 2500000 in
theorem prefix_eq (n : Nat) (small : n ≤ 134) :
    (VarintPut.reference (UInt64.ofNat n)).map UInt8.toBitVec = prefixBytes n := by
  have exactEncoding : ∀ i : Fin 135,
      (VarintPut.reference (UInt64.ofNat i.val)).map UInt8.toBitVec = prefixBytes i.val := by
    decide +kernel
  exact exactEncoding ⟨n, by omega⟩

theorem length_bound {q : Request} (v : Valid q) : q.length ≤ 134 := by
  unfold Request.length
  have := v.size
  omega

theorem length_word (q : Request) :
    BitVec.ofNat 64 q.count + 1#64 = BitVec.ofNat 64 q.length := by
  rw [Request.length, BitVec.ofNat_add]

theorem contents {q : Request} (v : Valid q) :
    reference q = prefixBytes q.length ++ q.bytes ++ [10] := by
  unfold reference
  rw [prefix_eq q.length (length_bound v)]

theorem bounds {q : Request} (v : Valid q) :
    (reference q).length = q.total ∧ q.total ≤ 136 := by
  rw [contents v, List.length_append, List.length_append]
  have size := v.size
  unfold Request.count at size
  simp only [Request.total, Request.width, Request.short, prefixBytes, Request.length, Request.count]
  split <;> simp only [List.length_cons, List.length_nil] <;> omega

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

theorem short_test {q : Request} (v : Valid q) :
    (BitVec.ofNat 64 q.length).toNat < 128 ↔ q.short := by
  have s : q.length ≤ 134 := length_bound v
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rfl

theorem layout_eq {M : Type} (put : M → Word → Byte → M) (store : M → Word → Word → M)
    (dst : Word) {q : Request} (v : Valid q) (m : M) :
    layout put store dst q m = referenceLayout put store dst q m := by
  unfold referenceLayout
  rw [prefix_eq q.length (length_bound v), (bounds v).1]
  by_cases h : q.length < 128 <;>
    simp [prefixBytes, layout, dest, Request.width, Request.short, h]

theorem total_short {q : Request} (h : q.short) :
    BitVec.ofNat 64 q.total = BitVec.ofNat 64 q.length + 1 := by
  simp [Request.total, Request.width, h, BitVec.ofNat_add]

theorem total_long {q : Request} (h : ¬q.short) :
    BitVec.ofNat 64 q.total = BitVec.ofNat 64 q.length + 2 := by
  simp [Request.total, Request.width, h, BitVec.ofNat_add]

end Libp2p.MsProtoPut
