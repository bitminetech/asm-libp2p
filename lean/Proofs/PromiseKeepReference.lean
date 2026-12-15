import Reference.PromiseKeep

namespace Libp2p.PromiseKeep

theorem first (table : Word) : record table 0 = table := by simp [record]

theorem next (table : Word) (i : Nat) : record table i + 56 = record table (i+1) := by
  simp [record, Nat.add_mul, BitVec.ofNat_add, BitVec.add_assoc]

theorem remaining {n : Nat} (h : n + 1 ≤ capacity) :
    BitVec.ofNat 64 (n+1) ≠ 0#64 := by
  unfold capacity at h
  intro eq
  have val := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n+1 < 2^64)] at val
  change n+1 = 0 at val
  omega

theorem decrease (n : Nat) : BitVec.ofNat 64 (n+1) - 1 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ (1#64)

theorem fits {table p : Word} (h : InTable table p) {d j : Nat} (hd : d ≤ 48) (hj : j < 8) :
    ∃ n < tableBytes, p + BitVec.ofNat 64 d + BitVec.ofNat 64 j = table + BitVec.ofNat 64 n := by
  obtain ⟨i,hi,rfl⟩ := h
  unfold capacity at hi
  exact ⟨i*56 + d + j, by unfold tableBytes; omega, by
    simp [record, BitVec.ofNat_add, BitVec.add_assoc]⟩

theorem room {table p : Word} (h : InTable table p) {d : Nat} (hd : d < 56) :
    ∃ n < tableBytes, p + BitVec.ofNat 64 d = table + BitVec.ofNat 64 n := by
  obtain ⟨i,hi,rfl⟩ := h
  unfold capacity at hi
  exact ⟨i*56 + d, by unfold tableBytes; omega, by simp [record, BitVec.ofNat_add, BitVec.add_assoc]⟩

def Ahead (table : Word) (idx : Nat) (a : Word) : Prop :=
  ∃ i, idx ≤ i ∧ i < capacity ∧ ∃ d < 56, a = record table i + BitVec.ofNat 64 d

theorem Ahead.weaken {table a : Word} {idx : Nat} (h : Ahead table (idx+1) a) :
    Ahead table idx a := by
  obtain ⟨i,hi,lt,rest⟩ := h
  exact ⟨i,by omega,lt,rest⟩

theorem Ahead.apart {table a p : Word} {idx : Nat} (h : Ahead table (idx+1) a)
    (atRow : p = record table idx) {j : Nat} (hj : j < 8) :
    a ≠ p + BitVec.ofNat 64 j := by
  obtain ⟨i,hi,lt,d,hd,rfl⟩ := h
  unfold capacity at lt
  rw [atRow, record, record, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  intro eq
  have eq2 := congrArg (fun x => x - table) eq
  simp only [BitVec.add_comm table, BitVec.add_sub_cancel] at eq2
  have e := congrArg BitVec.toNat eq2
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i*56 + d < 2^64),
    Nat.mod_eq_of_lt (by omega : idx*56+j < 2^64)] at e
  omega

theorem beforeEnd {q : Request} (v : Valid q) {i : Nat} (lt : i < q.count) :
    BitVec.ofNat 64 i ≠ size q := by
  have upper := v.2.1
  intro eq
  have e := congrArg BitVec.toNat eq
  simp only [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega : q.count < 2^64)] at e
  omega

def delta (q : Request) (e : Entry) : Nat → Word
  | 0 => 0
  | i+1 => delta q e i ||| ((q.data i).setWidth 64 ^^^ (e.data i).setWidth 64)

theorem delta_zero (q : Request) (e : Entry) (n : Nat) :
    delta q e n = 0#64 ↔ ∀ i < n, q.data i = e.data i := by
  induction n with
  | zero => simp [delta]
  | succ n ih =>
    rw [delta, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, ih]
    constructor
    · rintro ⟨earlier, last⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lower | rfl
      · exact earlier i lower
      · simpa using congrArg (BitVec.setWidth 8) last
    · intro all
      exact ⟨fun i hi => all i (by omega), congrArg (BitVec.setWidth 64) (all n (by omega))⟩

theorem matches_iff (q : Request) (e : Entry) :
    sameID q e = true ↔ delta q e q.count = 0#64 := by
  simp [sameID, delta_zero]

theorem scan_mem {α : Type} {table : Word} {stop : List α}
    {visit : Word → Tag → List α} {o : α} {p : Word} {tags : List Tag}
    (seen : o ∈ scan stop visit p tags)
    (index : Nat) (address : p = record table index) (bound : index + tags.length ≤ capacity) :
    o ∈ stop ∨ ∃ row tag, InTable table row ∧ o ∈ visit row tag := by
  induction tags generalizing p index with
  | nil => exact .inl seen
  | cons tag tail ih =>
    simp only [List.length_cons] at bound
    rw [scan] at seen
    rcases List.mem_append.mp seen with now|later
    · exact .inr ⟨p, tag, ⟨index,by omega,address⟩,now⟩
    · exact ih later (index+1) (by rw [address]; exact next _ _) (by omega)

theorem byte_mem {α : Type} {stop : List α} {visit : Nat → List α} {o : α} {i n : Nat}
    (seen : o ∈ compareBytes stop visit i n) :
    o ∈ stop ∨ ∃ j < i+n, o ∈ visit j := by
  induction n generalizing i with
  | zero => exact .inl seen
  | succ n ih =>
    rw [compareBytes] at seen
    rcases List.mem_append.mp seen with now|later
    · exact .inr ⟨i,by omega,now⟩
    · rcases ih later with done|⟨j,lt,incl⟩
      · exact .inl done
      · exact .inr ⟨j,by omega,incl⟩

end Libp2p.PromiseKeep
