import Requirements.FanoutList
import Proofs.CandidatesAddresses
import Proofs.ShuffleOrder

namespace Libp2p.FanoutList

variable {q : Request} {i : Nat}

theorem pool_bound (q : Request) : (pool q).length ≤ q.count :=
  Candidates.selected_bound (initial q) q.count

theorem limit_bound (q : Request) : limit q ≤ q.count :=
  Nat.le_trans (Nat.min_le_left _ _) (pool_bound q)

theorem active (v : Candidates.Valid (initial q)) (hi : i < (pool q).length) :
    Shuffle.order q.key q.counter (pool q).length i < (pool q).length := by
  let j := Shuffle.order q.key q.counter (pool q).length i
  apply Classical.byContradiction
  intro h
  have hj : (pool q).length ≤ j := Nat.le_of_not_lt h
  have fix := Shuffle.order_outside q.key q.counter (pool q).length
    (Nat.le_trans (pool_bound q) v.capacity) j hj
  have eq : j = i := (Shuffle.order_perm q.key q.counter (pool q).length).1 fix
  exact Nat.not_le_of_lt hi (eq ▸ hj)

theorem permuted_bound (v : Candidates.Valid (initial q)) (hi : i < limit q) :
    (permuted q i).toNat < q.count := by
  have hj := active v (Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _))
  have mem : permuted q i ∈ pool q := by
    simp only [permuted, Shuffle.reference, Function.comp_apply,
      List.getElem?_eq_getElem hj, Option.getD_some]
    exact List.getElem_mem _
  obtain ⟨j,hj',eq⟩ := List.mem_map.mp mem
  have bound : j < q.count := List.mem_range.mp (List.mem_filter.mp hj').1
  rw [← eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  · exact bound
  · have cap : q.count ≤ 65536 := v.capacity
    omega

theorem shuffled {xs : Nat → Index} (v : Candidates.Valid (initial q))
    (contents : ∀ j x, (pool q)[j]? = some x → xs j = x) (hi : i < (pool q).length) :
    Shuffle.reference q.key q.counter (pool q).length xs i = permuted q i := by
  have hj := active v hi
  simp only [permuted, Shuffle.reference, Function.comp_apply,
    List.getElem?_eq_getElem hj, Option.getD_some]
  exact contents _ _ (List.getElem?_eq_getElem hj)

theorem rows_step (q : Request) (i : Nat) :
    rowsAt q (i+1) = mark (rowsAt q i) (permuted q i) := by
  simp [rowsAt,List.range_succ]

theorem rows_complete (h : q.previous = 0) :
    rowsAt q (limit q) = finalRows q := by
  simp only [rowsAt,finalRows,selected,if_pos h]

theorem rows_saved (h : q.previous ≠ 0) : finalRows q = q.rows := by
  simp only [finalRows,selected,if_neg h,List.foldl_nil]

namespace SamePublic

variable {a b : Args}

theorem pool_eq (h : SamePublic a b) : pool a.q = pool b.q :=
  congrArg Candidates.reference h.2.2.2.2.2.2.1

theorem limit_eq (h : SamePublic a b) : limit a.q = limit b.q := by
  unfold limit
  rw [h.pool_eq,h.2.2.2.2.2.2.2.2.1]

theorem permuted_eq (h : SamePublic a b) (empty : a.q.previous = 0)
    (hi : i < limit a.q) : permuted a.q i = permuted b.q i := by
  have eq := h.2.2.2.2.2.2.2.2.2 empty i (Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _))
  simp only [permuted, Shuffle.reference, Function.comp_apply]
  rw [eq,h.pool_eq]

theorem selected_eq (h : SamePublic a b) : selected a.q = selected b.q := by
  have prev := h.2.2.2.2.2.2.2.1
  unfold selected
  rw [← prev,← h.limit_eq]
  split
  · next he =>
      exact List.map_congr_left fun _ hi => h.permuted_eq he (List.mem_range.mp hi)
  · rfl

theorem final_eq (h : SamePublic a b) : finalScan a.q = finalScan b.q := by
  have init := h.2.2.2.2.2.2.1
  have cnt : a.q.count = b.q.count := congrArg Candidates.Request.count init
  have st : a.q.stride = b.q.stride := congrArg Candidates.Request.stride init
  have now : a.q.now = b.q.now := congrArg Candidates.Request.now init
  have rows : a.q.rows = b.q.rows := congrArg Candidates.Request.rows init
  unfold finalScan finalRows
  rw [cnt,st,now,h.selected_eq,rows]

end SamePublic
end Libp2p.FanoutList
