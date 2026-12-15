import Reference.AllocSlot

namespace Libp2p.AllocSlot

theorem first (q : Request) : atIndex q 0 = BitVec.ofNat 64 q.offset := by simp [atIndex]

theorem next (q : Request) (i : Nat) :
    atIndex q i + BitVec.ofNat 64 (stride q) = atIndex q (i+1) := by
  simp [atIndex,Nat.add_mul,BitVec.ofNat_add,BitVec.add_assoc]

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

theorem packed {head : Word} (empty : head >>> 32 = 0#64) :
    (head + 1#64 ||| 0x100000000#64) = nextHeader head := by
  have lim : head.toNat < 2^32 := by
    have h := congrArg BitVec.toNat empty
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at h
    omega
  by_cases carry : head.toNat = 4294967295
  · have eq : head = 4294967295#64 := BitVec.eq_of_toNat_eq carry
    rw [eq]
    decide +kernel
  · unfold nextHeader
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add,BitVec.toNat_setWidth]
    omega

def bytes (n : Nat) : Word := BitVec.ofNat 64 (8*n)

theorem bytes_next (n : Nat) : bytes n + 8#64 = bytes (n+1) := by
  simp [bytes,Nat.mul_add,BitVec.ofNat_add]

theorem reduceBytes (n : Nat) : bytes (n+1) - 8#64 = bytes n := by
  rw [← bytes_next, BitVec.add_sub_cancel]

theorem bytes_nonzero {n : Nat} (h : n ≤ 209) : bytes (n+1) ≠ 0#64 := by
  intro eq
  have val := congrArg BitVec.toNat eq
  simp [bytes] at val
  omega

theorem fits {q : Request} {off : Word} (inside : InTable q off)
    (table : Word) {i j : Nat} (bound : i ≤ q.payload) (small : j < 8) :
    ∃ d < extent q, table + off + bytes i + BitVec.ofNat 64 j =
      table + BitVec.ofNat 64 q.offset + BitVec.ofNat 64 d := by
  obtain ⟨idx,lt,rfl⟩ := inside
  have last := Nat.mul_le_mul_right (stride q) lt
  rw [Nat.succ_mul] at last
  refine ⟨idx * stride q + 8*i + j,?_,?_⟩
  · unfold extent
    have size : stride q = 8*(q.payload+1) := rfl
    omega
  · simp [atIndex,bytes,BitVec.ofNat_add,BitVec.add_assoc]

theorem covers {q : Request} {table out p : Word} (w : Writable q table out p) {j : Nat} (hj : j < 8) :
    Owned q table out (p + BitVec.ofNat 64 j) := by
  rcases w with rfl|⟨off,h,i,lt,rfl⟩
  · exact .inr ⟨j,hj,rfl⟩
  · exact .inl (fits h table lt hj)

theorem start {q : Request} {table out off : Word} (h : InTable q off) :
    Writable q table out (table + off) :=
  .inr ⟨off,h,0,Nat.zero_le _,by simp⟩

theorem scan_mem {α : Type} {q : Request} {table : Word} {stop advance : List α}
    {test found : Word → List α} {o : α} {p : Word} {flags : List Bool}
    (seen : o ∈ scan stop test advance found (BitVec.ofNat 64 (stride q)) p flags)
    (index : Nat) (address : p = table + atIndex q index) (size : index + flags.length ≤ q.heads.length) :
    o ∈ stop ∨ o ∈ advance ∨ ∃ off, InTable q off ∧ (o ∈ test (table+off) ∨ o ∈ found (table+off)) := by
  induction flags generalizing p index with
  | nil => exact .inl seen
  | cons flag tail ih =>
    simp only [List.length_cons] at size
    have inside : InTable q (atIndex q index) := ⟨index,by omega,rfl⟩
    rw [scan] at seen
    rcases List.mem_append.mp seen with now|later
    · exact .inr (.inr ⟨_,inside,.inl (by rw [← address];exact now)⟩)
    cases flag
    · rcases List.mem_append.mp later with step|after
      · exact .inr (.inl step)
      · exact ih after (index+1) (by rw [address, BitVec.add_assoc, next]) (by omega)
    · exact .inr (.inr ⟨_,inside,.inr (by rw [← address];exact later)⟩)

theorem fill_mem {α : Type} {stop : List α} {visit : Word → List α} {o : α} {p row : Word} {n : Nat}
    (seen : o ∈ fill stop visit p n) (idx : Nat) (addr : p = row + bytes idx) :
    o ∈ stop ∨ ∃ j ≤ idx+n, o ∈ visit (row + bytes j) := by
  induction n generalizing p idx with
  | zero => exact .inl seen
  | succ n ih =>
    rw [fill] at seen
    have nextAddr : p+8 = row + bytes (idx+1) := by rw [addr,BitVec.add_assoc,← bytes_next];rfl
    rcases List.mem_append.mp seen with now|later
    · exact .inr ⟨idx+1,by omega,by rw [← nextAddr];exact now⟩
    · rcases ih later (idx+1) nextAddr with done|⟨j,lt,incl⟩
      · exact .inl done
      · exact .inr ⟨j,by omega,incl⟩

end Libp2p.AllocSlot
