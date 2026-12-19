import Requirements.FanoutMaintain
import Proofs.CandidatesAddresses
import Proofs.ShuffleOrder

namespace Libp2p.FanoutMaintain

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

theorem rows_complete (q : Request) :
    rowsAt q (limit q) = finalRows q := rfl

theorem retained_bound (q : Request) : (retained q).length ≤ q.count := by
  unfold retained
  split
  · exact Nat.zero_le _
  · exact Candidates.selected_bound (intake q) q.count

theorem kept_bound (v : Candidates.Valid (initial q)) (hi : i < (retained q).length) :
    ((retained q)[i]?.getD 0).toNat < q.count := by
  rw [List.getElem?_eq_getElem hi,Option.getD_some]
  have h := List.getElem_mem hi
  generalize (retained q)[i] = x at h ⊢
  unfold retained at h
  split at h
  · contradiction
  · obtain ⟨j,inside,eq⟩ := List.mem_map.mp h
    have hj : j < q.count := List.mem_range.mp (List.mem_filter.mp inside).1
    have cap : q.count ≤ 65536 := v.capacity
    rw [← eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hj

theorem kept_step (hi : i < (retained q).length) :
    keptAt q (i+1) = mark (keptAt q i) ((retained q)[i]?.getD 0) := by
  simp only [keptAt,List.take_add_one,Option.toList_some,List.foldl_append,List.foldl_cons,List.foldl_nil,
    List.getElem?_eq_getElem hi,Option.getD_some]

theorem kept_complete (q : Request) : keptAt q (retained q).length = survivors q := by
  simp [keptAt,survivors]

theorem cleared_complete (q : Request) : clearedAt q q.count = cleared q := by
  funext j
  by_cases h : j < q.count <;> simp [clearedAt,cleared,h]

theorem filled (h : goal q ≤ (retained q).length) :
    finalRows q = survivors q ∧ sizeAfter q = word (retained q).length ∧
    counterAfter q = q.counter := by
  simp [finalRows,selected,sizeAfter,counterAfter,limit,deficit,Nat.sub_eq_zero_of_le h,
    Nat.not_lt.mpr h,word]

namespace SamePublic

variable {a b : Args}

theorem expired_eq (h : SamePublic a b) : expired a.q = expired b.q := by
  have now : a.q.now = b.q.now := congrArg Candidates.Request.now h.scan
  unfold expired
  rw [h.ttl,now,h.last]

theorem retained_eq (h : SamePublic a b) : retained a.q = retained b.q := by
  simp only [retained, h.expired_eq, h.scan]

theorem goal_eq (h : SamePublic a b) : goal a.q = goal b.q := by
  simp only [goal,h.expired_eq,h.degree]

theorem deficit_eq (h : SamePublic a b) : deficit a.q = deficit b.q := by
  rw [deficit,deficit,h.goal_eq,h.retained_eq]

theorem initial_eq (h : SamePublic a b) : initial a.q = initial b.q := by
  have cnt : a.q.count = b.q.count := congrArg Candidates.Request.count h.scan
  have st : a.q.stride = b.q.stride := congrArg Candidates.Request.stride h.scan
  have now : a.q.now = b.q.now := congrArg Candidates.Request.now h.scan
  have floor : a.q.floor = b.q.floor := congrArg Candidates.Request.floor h.scan
  have rows : a.q.rows = b.q.rows := congrArg Candidates.Request.rows h.scan
  unfold initial survivors cleared
  rw [cnt,st,now,floor,h.retained_eq,rows]

theorem pool_eq (h : SamePublic a b) : pool a.q = pool b.q :=
  congrArg Candidates.reference h.initial_eq

theorem limit_eq (h : SamePublic a b) : limit a.q = limit b.q := by
  unfold limit
  rw [h.pool_eq,h.deficit_eq]

theorem permuted_eq (h : SamePublic a b) (need : (retained a.q).length < goal a.q)
    (hi : i < limit a.q) : permuted a.q i = permuted b.q i := by
  have eq := h.order need i (Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _))
  simp only [permuted, Shuffle.reference, Function.comp_apply]
  rw [eq,h.pool_eq]

end SamePublic
end Libp2p.FanoutMaintain
