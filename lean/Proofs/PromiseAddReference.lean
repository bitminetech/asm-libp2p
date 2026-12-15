import Reference.PromiseAdd

namespace Libp2p.PromiseAdd

theorem first (table : Word) : record table 0 = table := by simp [record]

theorem next (table : Word) (i : Nat) : record table i + 56 = record table (i+1) := by
  simp [record, Nat.add_mul, BitVec.ofNat_add, BitVec.add_assoc]

theorem remaining {n : Nat} (h : n + 1 ≤ capacity) :
    BitVec.ofNat 64 (n+1) ≠ 0#64 := by
  unfold capacity at h
  intro eq
  have val := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n+1 < 2^64)] at val
  change n+1 = 0 at val
  omega

theorem decrease (n : Nat) : BitVec.ofNat 64 (n+1) - 1 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ (1#64)

theorem fits {table p : Word} (h : InTable table p) {d j : Nat} (hd : d ≤ 48) (hj : j < 8) :
    ∃ n < tableBytes, p + BitVec.ofNat 64 d + BitVec.ofNat 64 j = table + BitVec.ofNat 64 n := by
  obtain ⟨i,hi,rfl⟩ := h
  unfold capacity at hi
  exact ⟨i*56 + d + j, by unfold tableBytes; omega, by
    simp [record, BitVec.ofNat_add, BitVec.add_assoc]⟩

theorem scan_mem {α : Type} {table : Word} {stop advance : List α}
    {test found : Word → List α} {o : α} {p : Word} {flags : List Bool}
    (seen : o ∈ scan stop test advance found p flags)
    (index : Nat) (address : p = record table index) (size : index + flags.length ≤ capacity) :
    o ∈ stop ∨ o ∈ advance ∨ ∃ row, InTable table row ∧ (o ∈ test row ∨ o ∈ found row) := by
  induction flags generalizing p index with
  | nil => exact .inl seen
  | cons flag tail ih =>
    simp only [List.length_cons] at size
    have inside : InTable table p := ⟨index, by omega, address⟩
    rw [scan] at seen
    rcases List.mem_append.mp seen with now|later
    · exact .inr (.inr ⟨p,inside,.inl now⟩)
    cases flag
    · rcases List.mem_append.mp later with step|after
      · exact .inr (.inl step)
      · exact ih after (index+1) (by rw [address]; exact next _ _) (by omega)
    · exact .inr (.inr ⟨p,inside,.inr later⟩)

end Libp2p.PromiseAdd
