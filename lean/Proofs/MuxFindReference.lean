import Reference.MuxFind

namespace Libp2p.MuxFind

theorem lookup_nil (q : Request) : lookup q [] = 0#64 := rfl

theorem lookup_cons (q : Request) (e : Entry) (tail : List Entry) :
    lookup q (e :: tail) = if qualifies q e then location q e else lookup q tail := by
  unfold lookup
  cases h : qualifies q e <;> simp [h]

theorem header_fits {q : Request} (v : Valid q) : 2008 ≤ q.extent := by
  have h : 2008 ≤ q.table := v.geometry.startAfterHeader
  have f : q.table + q.slots * Stream.stride ≤ q.extent := v.geometry.inState
  omega

theorem slot_bound {q : Request} {e : Entry} (v : Valid q) (h : e ∈ q.chain) :
    0 < offset q e ∧ offset q e % 8 = 0 ∧ offset q e + 368 ≤ q.extent := by
  have bound := v.bounded e h
  have aligned : q.table % 8 = 0 := v.geometry.aligned
  have header : 2008 ≤ q.table := v.geometry.startAfterHeader
  have fits : q.table + q.slots * 368 ≤ q.extent := v.geometry.inState
  unfold offset Stream.stride
  omega

theorem present {q : Request} {e : Entry} (v : Valid q) (h : e ∈ q.chain) :
    BitVec.ofNat 64 e.index ≠ sentinel := by
  have bound := v.bounded e h
  have lim : q.slots ≤ 1048576 := v.geometry.countLimit
  intro eq
  have m := congrArg BitVec.toNat eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at m
  change e.index = 18446744073709551615 at m
  omega

theorem location_eq (q : Request) (e : Entry) :
    BitVec.ofNat 64 q.table + BitVec.ofNat 64 e.index * 368#64 = location q e := by
  simp [location, offset, Stream.stride, BitVec.ofNat_add, BitVec.ofNat_mul]

theorem location_eq_rev (q : Request) (e : Entry) :
    BitVec.ofNat 64 e.index * 368#64 + BitVec.ofNat 64 q.table = location q e := by
  rw [BitVec.add_comm,location_eq]

theorem outcome {q : Request} (v : Valid q) :
    reference q = 0#64 ∨ ∃ e ∈ q.chain, qualifies q e = true ∧
      reference q = location q e ∧ 0 < offset q e ∧ offset q e + 368 ≤ q.extent := by
  unfold reference lookup
  cases h : q.chain.find? (qualifies q) with
  | none => exact .inl rfl
  | some e =>
    have inside := List.mem_of_find?_eq_some h
    have valid := slot_bound v inside
    exact .inr ⟨e,inside,List.find?_some h,rfl,valid.1,valid.2.2⟩

theorem scan_same {α : Type} (state : Word) {q r : Request} (pub : SameLayout q r)
    (empty : List α) (test side advance : Word → List α) :
    scan state q empty test side advance q.chain = scan state r empty test side advance r.chain := by
  obtain ⟨table,id,bit,rows⟩ := pub
  generalize q.chain = es, r.chain = fs at rows ⊢
  induction rows with
  | nil => rfl
  | @cons e f es fs pair _ ih =>
    obtain ⟨index,ident,flag⟩ := pair
    simp only [scan, qualifies, record, location, offset, table, id, bit, index, ident, flag, ih]

theorem scan_bound {α : Type} (state : Word) (q : Request)
    (empty : List α) (test side advance : Word → List α) (n : Nat)
    (max : ∀ p, (test p).length + (side p).length + (advance p).length ≤ n)
    (rows : List Entry) :
    (scan state q empty test side advance rows).length ≤ n * rows.length + empty.length := by
  induction rows with
  | nil => simp [scan]
  | cons e es ih =>
    have cap := max (record state q e)
    simp only [scan,List.length_cons,Nat.mul_succ]
    split <;> split <;> simp only [List.length_append,List.length_nil] <;> omega

theorem scan_mem {α : Type} {state : Word} {q : Request}
    {empty : List α} {test side advance : Word → List α} {event : α}
    (seen : event ∈ scan state q empty test side advance q.chain) :
    event ∈ empty ∨ ∃ e ∈ q.chain, event ∈ test (record state q e) ++
      side (record state q e) ++ advance (record state q e) := by
  generalize q.chain = es at seen ⊢
  induction es with
  | nil => exact .inl seen
  | cons e es ih =>
    rw [scan] at seen
    rcases List.mem_append.mp seen with pre|post
    · right
      refine ⟨e,List.mem_cons_self, List.mem_append_left _ ?_⟩
      split at pre
      · exact pre
      · exact List.mem_append_left _ (by simpa using pre)
    · split at post
      · cases post
      rcases List.mem_append.mp post with adv|later
      · exact .inr ⟨e,List.mem_cons_self,List.mem_append_right _ adv⟩
      rcases ih later with last|⟨f,member,h⟩
      · exact .inl last
      · exact .inr ⟨f,.tail _ member,h⟩

end Libp2p.MuxFind
