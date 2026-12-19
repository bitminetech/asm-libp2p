import Proofs.CtlPruneReference
import Proofs.RandomBlockMaterial

namespace Libp2p.CtlPrune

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

theorem Args.cellData (hi : i < a.q.count) (hx : covers (a.cell i) 64 x) : a.data x :=
  data_of (p := a.cells) (n := 64*a.q.count) (by simp [buffers])
    (covers.slice (i := 64*i) hx (by omega))

theorem Args.topicData (hi : i < a.q.count) (hx : covers (a.topic i) 456 x) : a.data x :=
  data_of (p := a.topics) (n := 456*a.q.count) (by simp [buffers])
    (covers.slice (i := 456*i) hx (by omega))

theorem Args.writesData (h : a.writes x) : a.data x := by
  rcases h with ⟨i,found,edit⟩
  have hi := targetBound _ found
  rcases edit with back|⟨_,fail|member|mesh⟩
  · exact cellData hi (covers.slice (i := 16) back (by decide))
  · exact cellData hi (covers.slice (i := 40) fail (by decide))
  · exact cellData hi (member.within (by decide))
  · exact topicData hi (covers.slice (i := 288) mesh (by decide))

end Libp2p.CtlPrune
