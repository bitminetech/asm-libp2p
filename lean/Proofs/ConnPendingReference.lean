import Reference.ConnPending

namespace Libp2p.ConnPending

theorem lookup_nil (q : Request) : lookup q [] = 0#64 := rfl

theorem lookup_cons (q : Request) (e : Entry) (tail : List Entry) :
    lookup q (e :: tail) = if active q e then 1 else lookup q tail := by
  simp only [lookup,List.any_cons]
  by_cases h : active q e <;> simp [h]

theorem outcome (q : Request) : Outcome q := by
  constructor
  · unfold reference lookup
    split <;> first | exact .inr rfl | split <;> simp
  · simp [reference, lookup, List.any_eq_true]
    grind

theorem credit_bound (e : Entry) : e.credit ≠ 0 ↔ 65536 ≤ e.recv.toNat := by
  have lim := e.recv.isLt
  change e.recv &&& (BitVec.allOnes 64 <<< (16 : Nat)) ≠ 0 ↔ _
  rw [← BitVec.shiftLeft_ushiftRight]
  simp only [ne_eq, ← BitVec.toNat_inj, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,show (0 : Word).toNat = 0 from rfl]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem credit_shift (e : Entry) : e.recv >>> 16 ≠ 0 ↔ e.credit ≠ 0 := by
  rw [credit_bound]
  simp only [ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (0 : Word).toNat = 0 from rfl]
  omega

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

theorem scan_same {α : Type} (state : Word) {q r : Request} (pub : SameLayout q r) (p : Parts α) :
    scan state q p q.chain = scan state r p r.chain := by
  obtain ⟨table,_,_,mux,rows⟩ := pub
  generalize q.chain = es, r.chain = fs at rows ⊢
  induction rows with
  | nil => rfl
  | @cons e f es fs pair _ ih =>
    obtain ⟨index,control,fin,credit,queue,window⟩ := pair
    simp only [scan,visit,active,record,location,offset,table,index,control,fin,credit,queue,window,mux,ih]

def allParts {α : Type} (p : Parts α) (a : Word) :=
  p.flags a ++ p.fin ++ p.credit a ++ p.queue a ++ p.mux ++ p.window a ++ p.advance a

theorem scan_bound {α : Type} (state : Word) (q : Request) (p : Parts α) (n : Nat)
    (max : ∀ a, (allParts p a).length ≤ n) (rows : List Entry) :
    (scan state q p rows).length ≤ n * rows.length + p.empty.length := by
  induction rows with
  | nil => simp [scan]
  | cons e es ih =>
    have cap := max (record state q e)
    simp only [allParts,List.length_append] at cap
    simp only [scan,visit,List.length_cons,Nat.mul_succ]
    repeat' first | split
    all_goals simp only [List.length_append,List.length_nil] <;> omega

theorem scan_mem {α : Type} {state : Word} {q : Request} {p : Parts α} {event : α}
    (seen : event ∈ scan state q p q.chain) :
    event ∈ p.empty ∨ ∃ e ∈ q.chain, event ∈ allParts p (record state q e) := by
  generalize q.chain = es at seen ⊢
  induction es with
  | nil => exact .inl seen
  | cons e es ih =>
    rw [scan] at seen
    rcases List.mem_append.mp seen with pre|post
    · right
      refine ⟨e,List.mem_cons_self,?_⟩
      unfold visit at pre
      repeat' split at pre
      all_goals simp only [allParts,List.mem_append,List.not_mem_nil,or_false] at pre ⊢
      all_goals grind
    · split at post
      · cases post
      rcases List.mem_append.mp post with adv|later
      · exact .inr ⟨e,List.mem_cons_self,List.mem_append_right _ adv⟩
      rcases ih later with last|⟨f,member,h⟩
      · exact .inl last
      · exact .inr ⟨f,.tail _ member,h⟩

end Libp2p.ConnPending
