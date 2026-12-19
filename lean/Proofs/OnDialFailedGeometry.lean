import Requirements.OnDialFailed
import Proofs.RandomBlockMaterial

namespace Libp2p.OnDialFailed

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


theorem Args.edit (_g : Geometry a) (h : a.editWord p) (_hx : covers p 8 x) : a.writes x := by
  cases h

theorem rowFit (g : Geometry a) (hit : offset a.q ≠ 0) :
    offset a.q + 1680 ≤ a.extent := by
  unfold offset Lookup.result Conn.lookup at hit ⊢
  dsimp only at hit ⊢
  split at hit <;> rename_i bound
  · rw [if_pos bound]
    split at hit <;> rename_i live
    · rw [if_pos live]
      have hi := g.valid.inState
      unfold Conn.stride at *
      omega
    · contradiction
  · contradiction

theorem Args.readable (g : Geometry a) (h : a.readWord p) (hx : covers p 8 x) : a.data x := by
  cases h with
  | header hit =>
    have fit := rowFit g hit
    exact Args.data_of (p:=a.state) (n:=a.extent) (by simp [buffers]) (hx.slice (by omega))
  | flags hit =>
    have fit := rowFit g hit
    have sub : covers a.connection 16 x := covers.slice (i:=8) hx (by decide)
    exact Args.data_of (p:=a.state) (n:=a.extent) (by simp [buffers]) (sub.slice (by omega))

theorem offsetTest (g : Geometry a) : word (offset a.q) = 0 ↔ offset a.q = 0 := by
  have hi := g.spans a.state a.extent (by simp [Args.buffers])
  by_cases miss : offset a.q = 0
  · simp [miss,word]
  have fit := rowFit g miss
  rw [← BitVec.toNat_inj,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rfl

theorem phaseTest (q : Request) : (phase q).setWidth 64 = 7 ↔ phase q = 7 := by
  rw [← BitVec.toNat_inj,← BitVec.toNat_inj]
  simp [Nat.mod_eq_of_lt (show (phase q).toNat < 18446744073709551616 by omega)]

theorem dialTest (q : Request) : (phase q).setWidth 64 = 1 ↔ phase q = 1 := by
  rw [← BitVec.toNat_inj,← BitVec.toNat_inj]
  simp [Nat.mod_eq_of_lt (show (phase q).toNat < 18446744073709551616 by omega)]

end Libp2p.OnDialFailed
