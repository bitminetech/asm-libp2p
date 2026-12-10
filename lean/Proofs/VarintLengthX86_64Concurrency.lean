import Proofs.VarintLengthX86_64

namespace Libp2p.VarintLength.X86_64
open X86

/-- Bytewise memory equivalence and disjoint write commutation adapted from
asm-discv5 Discv5ENREndpointX86_64Concurrency. -/
def ReadEq (m n : Mem) : Prop := ∀ a, m.read a = n.read a

theorem readEq_patch {m m' : Mem} (same : ReadEq m m') (a : Val) (b : BitVec 8) :
    ReadEq (m.write a b) (m'.write a b) := by
  intro p
  by_cases eq : p = a
  · subst p
    simp
  · simpa only [Mem.read_write_ne _ _ _ _ eq] using same p

theorem write_commute (m : Mem) (a p : Val) (b v : BitVec 8) (apart : a ≠ p) :
    ReadEq ((m.write a b).write p v) ((m.write p v).write a b) := by
  intro q
  by_cases left : q = a
  · subst q
    simp [apart]
  · by_cases right : q = p
    · subst q
      simp [apart.symm]
    · simp [left, right]

theorem writeN_commute {m m' : Mem} {a : Val} {b : BitVec 8}
    (same : ReadEq m' (m.write a b)) (p v : Val) (n : Nat)
    (away : ∀ i < n, a ≠ p + BitVec.ofNat 64 i) :
    ReadEq (m'.writeN p v n) ((m.writeN p v n).write a b) := by
  induction n generalizing m m' p v with
  | zero => exact same
  | succ n ih =>
    have head : a ≠ p := by simpa using away 0 (by omega)
    have tail (i : Nat) (inside : i < n) : a ≠ p + 1#64 + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact away (1+i) (by omega)
    let w := v.setWidth 8
    have edge : ReadEq (m'.write p w) ((m.write p w).write a b) :=
      fun q => (readEq_patch same p w q).trans (write_commute m a p b w head q)
    exact ih edge _ _ tail


end Libp2p.VarintLength.X86_64
