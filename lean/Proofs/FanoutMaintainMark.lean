import Proofs.FanoutMaintainGeometry

namespace Libp2p.FanoutMaintain

variable {a : Args} {i : Nat} {l l' : Word → Word} {r r' : Word → Index}

structure Patch (p : Word) (l l' : Word → Word) (r r' : Word → Index) : Prop where
  word : ∀ x, disjoint p 8 x 8 → l' x = l x
  half : ∀ x, disjoint p 8 x 4 → r' x = r x

theorem Marked.advance (g : Geometry a) (h : Marked a i l r) (hi : i < limit a.q)
    (store : l' (a.flags (permuted a.q i).toNat) = l (a.flags (permuted a.q i).toNat) ||| 4)
    (keep : Patch (a.flags (permuted a.q i).toNat) l l' r r') :
    Marked a (i+1) l' r' := by
  let k := (permuted a.q i).toNat
  have hk : k < a.q.count := permuted_bound g.valid hi
  have sub : a.q.stride*k+8 ≤ Candidates.columnBytes (initial a.q) :=
    Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 64) _) (g.columnFit hk)
  have topic := g.columnTopic.left sub
  have drbg := g.columnDrbg.left sub
  have list := g.columnList.left sub
  have peers := g.peersColumn.flip.left sub
  obtain ⟨inputs,values,size,used,counter⟩ := h
  refine ⟨?_,?_,(keep.word _ (topic.right (i := 296) (by decide))).trans size,
    (keep.word _ (by simpa [word] using topic.right (i := 0) (k := 8) (by decide))).trans used,
    (keep.word _ (drbg.right (i := 32) (by decide))).trans counter⟩
  · intro j hj
    change j < a.q.count at hj
    obtain ⟨state,flags,stream,score,membership,backoff⟩ := inputs j hj
    change l (a.flags j) = (rowsAt a.q i j).membership at membership
    have table := peers.right (i := 184*j) (k := 184) (by omega)
    have st := (keep.half _ (table.right (i := 4) (by decide))).trans state
    have fl := (keep.word _ (table.right (i := 72) (by decide))).trans flags
    have sr := (keep.word _ (table.right (i := 80) (by decide))).trans stream
    have sc := (keep.word _ (table.right (i := 160) (by decide))).trans score
    have bo := (keep.word _ (g.flagsBackoff hk hj)).trans backoff
    change _ = (rowsAt a.q (i+1) j).state ∧
      _ = (rowsAt a.q (i+1) j).flags ∧ _ = (rowsAt a.q (i+1) j).stream ∧
      _ = (rowsAt a.q (i+1) j).score ∧ l' (a.flags j) = (rowsAt a.q (i+1) j).membership ∧
      _ = (rowsAt a.q (i+1) j).backoff
    rw [rows_step]
    by_cases eq : j = k
    · subst j
      simp only [mark,if_pos (show k = (permuted a.q i).toNat from rfl)]
      exact ⟨st,fl,sr,sc,store.trans (congrArg (· ||| 4) membership),bo⟩
    · change j ≠ (permuted a.q i).toNat at eq
      simp only [mark,if_neg eq]
      exact ⟨st,fl,sr,sc,(keep.word _ (g.flagsApart hk hj (Ne.symm eq))).trans membership,bo⟩
  · intro j hj
    have bound := Nat.lt_of_lt_of_le hj (Nat.le_trans (limit_bound a.q) g.count)
    exact (keep.half _ (list.right (i := 4*j) (by omega))).trans (values j hj)

theorem Marked.finish (h : Marked a (limit a.q) l r) : Output a l r :=
  ⟨h.1,h.2.2⟩

end Libp2p.FanoutMaintain
