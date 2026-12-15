import Requirements.McDropTail
import Proofs.HeapFreeFields
import Proofs.SeenDropTailReference

namespace Libp2p.McDropTail

theorem countFacts {q : Request} (v : Valid q) (nz : q.used ≠ 0) :
    word q.used ≠ 0#64 ∧ word q.used - 1#64 = word (q.used-1) := by
  have top := v.ring.table.countBound
  have le := v.ring.usedBound
  unfold McArgs.maxCapacity at top
  constructor
  · intro eq
    have := congrArg BitVec.toNat eq
    simp [word] at this
    omega
  · have h : q.used = q.used-1+1 := by omega
    conv => lhs; lhs; rw [h]
    simp [word,BitVec.ofNat_add]
    bv_omega

theorem rowBounds {q : Request} (v : Valid q) (nz : q.used ≠ 0) :
    row q % 8 = 0 ∧ row q + 80 ≤ q.index ∧ q.index ≤ q.heap.start := by
  have t := v.ring.table
  have bound : q.del.target.index < q.capacity := by
    rw [v.selected nz]
    exact Nat.mod_lt _ t.nonempty
  have h := Nat.mul_le_mul_right q.del.stride bound
  rw [Nat.succ_mul] at h
  have span := t.indexStart
  have a := t.entriesAligned
  have endIndex := t.indexFits
  obtain ⟨k,_,_,st⟩ := t.strideConfigured
  unfold McArgs.entryStride McArgs.fixedEntryBytes at st
  unfold row
  constructor
  · rw [Nat.add_mod,a,Nat.mul_mod,show q.del.stride % 8 = 0 by omega]
    simp
  · omega

theorem transferred {q : Request} (v : IdxDel.Valid q.del) {p a : Word} {P : Word → Prop}
    (sep : DisjointData p a q P)
    {r r' : Word → Word} {g g' : Word → Cell} {f f' : Word → BitVec 8}
    (data : IdxDel.DataAt r g f (cells p q) (a+8) (table p q) q.del)
    (words : ∀ x, Clear P x 8 → r' x = r x)
    (cellsEq : ∀ x, Clear P x 4 → g' x = g x)
    (bytes : ∀ x, ¬P x → f' x = f x) :
    IdxDel.DataAt r' g' f' (cells p q) (a+8) (table p q) q.del := by
  apply SeenDropTail.data_transport v data (fun i hi => words _ (sep.header i hi))
    (fun i hi => cellsEq _ (sep.slot i hi))
  · intro e he
    exact words _ (fun j hj => sep.rows e he j (by omega))
  · intro e he j hj
    apply bytes
    simpa [word,BitVec.ofNat_add,BitVec.add_assoc] using sep.rows e he (8+j) (by omega)

theorem inputs {q : HeapFree.Request} {p a : Word} {r r' : Word → Word}
    (h : HeapFree.Inputs r p a q) (arg : r' a = r a)
    (record : ∀ x ∈ HeapFree.inputFields q, r' (p+word x.1) = r (p+word x.1)) :
    HeapFree.Inputs r' p a q :=
  ⟨arg.trans h.1,fun x hx => (record x hx).trans (h.2 x hx)⟩

end Libp2p.McDropTail
