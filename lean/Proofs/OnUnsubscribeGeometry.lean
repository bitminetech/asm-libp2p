import Proofs.OnUnsubscribeBytes
import Proofs.RandomBlockMaterial

namespace Libp2p.OnUnsubscribe

variable {a : Args} {p r x y : Word} {m n k i j : Nat}

theorem disjoint.flip (h : disjoint p m r n) : disjoint r n p m :=
  fun z b c => h z c b

theorem covers.slice (h : covers (p + word i) n x) (fit : i+n ≤ m) :
    covers p m x := by
  obtain ⟨j,hj,eq⟩ := h
  exact ⟨i+j, by omega, by rw [eq,word,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem covers.within (h : covers p n x) (fit : n ≤ m) : covers p m x := by
  obtain ⟨j,hj,eq⟩ := h
  exact ⟨j, by omega, eq⟩

theorem disjoint.left (h : disjoint p m r n) (fit : i+k ≤ m) :
    disjoint (p + word i) k r n :=
  fun z hz => h z (hz.slice fit)

theorem disjoint.right (h : disjoint p m r n) (fit : i+k ≤ n) :
    disjoint p m (r + word i) k := (h.flip.left fit).flip

theorem separateOffsets {i j : Nat} (p : Word)
    (left : i+m ≤ 2^64) (right : j+n ≤ 2^64) (apart : i+m ≤ j ∨ j+n ≤ i) :
    disjoint (p + word i) m (p + word j) n := by
  rintro z ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
  rw [BitVec.add_assoc,BitVec.add_assoc,word,← BitVec.ofNat_add,← BitVec.ofNat_add] at eq
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj p).mp eq)
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at same
  omega

theorem Args.data_of (h : (p,n) ∈ a.buffers) (hx : covers p n x) : a.data x :=
  ⟨p,n,h,hx⟩


theorem Args.writesData (h : a.writes x) : a.data x :=
  data_of (p:=a.state) (n:=a.extent) (by simp [buffers]) h

theorem Args.topicData (g : Geometry a) (hi : i < a.q.count) (hx : covers (a.topic i) 456 x) :
    a.writes x := by
  have := g.layout
  exact (hx.slice (i := 456 * i) (m := 456*a.q.count) (by omega)).slice
    (i := a.topicStart) (by omega)

theorem Args.edit (g : Geometry a)
    (h : ∃ i, active a.q i ∧ (p = a.topic i+8 ∨ p = a.topic i)) (hx : covers p 8 x) :
    a.writes x := by
  obtain ⟨i,found,h⟩ := h
  apply topicData g (targetBound found.1)
  rcases h with rfl | rfl
  · exact hx.slice (i:=8) (by decide)
  · exact hx.within (by decide)

end Libp2p.OnUnsubscribe
