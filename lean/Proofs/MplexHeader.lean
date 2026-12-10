import Models.VarintPutARM64

namespace Libp2p.MplexHeader

def Span (base : BitVec 64) (size : Nat) (address : BitVec 64) : Prop :=
  ∃ index, index < size ∧ address = base + BitVec.ofNat 64 index

def Disjoint (base1 : BitVec 64) (size1 : Nat) (base2 : BitVec 64) (size2 : Nat) : Prop :=
  ∀ a, Span base1 size1 a → Span base2 size2 a → False

theorem subspan {base address : BitVec 64} {extent offset size : Nat}
    (fits : offset + size ≤ extent)
    (member : Span (base + BitVec.ofNat 64 offset) size address) :
    Span base extent address := by
  obtain ⟨i, hi, addressEq⟩ := member
  exact ⟨offset + i, by omega, by simpa only [BitVec.ofNat_add, BitVec.add_assoc] using addressEq⟩

theorem partition {base : BitVec 64} {left right : Nat} (fits : left + right ≤ 2^64) :
    Disjoint base left (base + BitVec.ofNat 64 left) right := by
  rintro a ⟨i, hi, hiAddr⟩ ⟨j, hj, hjAddr⟩
  have sum : left + j < 2^64 := by omega
  have first : i < 2^64 := by omega
  have same : BitVec.ofNat 64 i = BitVec.ofNat 64 (left + j) := by
    apply (BitVec.add_right_inj base).mp
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using hiAddr.symm.trans hjAddr
  have natural := congrArg BitVec.toNat same
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt first, Nat.mod_eq_of_lt sum] at natural
  omega

theorem words_disjoint (input : BitVec 64) : Disjoint input 8 (input + 8#64) 8 :=
  partition (left := 8) (right := 8) (by decide)

theorem results_disjoint (output : BitVec 64) : Disjoint output 24 (output + 24#64) 24 :=
  partition (left := 24) (right := 24) (by decide)

end Libp2p.MplexHeader
