import Requirements.ConnClose
import Proofs.RandomBlockMaterial

namespace Libp2p.ConnClose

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


theorem Args.writesData (h : a.writes x) : a.data x := by
  rcases h with h|h
  · exact data_of (p:=a.state) (n:=a.extent) (by simp [buffers]) h
  · exact data_of (p:=a.actions) (n:=a.q.capacity) (by simp [buffers]) h


theorem Args.edit (g : Geometry a) (h : a.editWord p) (hx : covers p 8 x) : a.writes x := by
  cases h
  have fit := g.valid
  exact .inl (hx.slice (by omega))

theorem Args.readable (g : Geometry a) (h : a.readWord p) (hx : covers p 8 x) : a.data x := by
  cases h with
  | header => exact a.writesData (a.edit g .header hx)
  | selected => exact Args.data_of (p:=a.input) (n:=16) (by simp [buffers]) (hx.slice (by decide))

theorem phaseTest (q : Request) : phase q - 1 < 6#64 ↔ active q := by
  unfold active
  by_cases zero : phase q = 0
  · rw [zero]
    decide
  have pos : (phase q).toNat ≠ 0 := by
    intro h
    exact zero (BitVec.eq_of_toNat_eq h)
  rw [BitVec.lt_def,BitVec.toNat_sub]
  change (2^64 - 1 + (phase q).toNat) % 2^64 < 6 ↔ _
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

end Libp2p.ConnClose
