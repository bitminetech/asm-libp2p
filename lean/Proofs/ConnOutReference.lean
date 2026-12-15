import Proofs.MsPutReference
import Reference.ConnOut

namespace Libp2p.ConnOut

theorem size {q : Request} (v : Valid q) :
    (wire q).length = q.message.total ∧ q.message.total ≤ 136 := MsPut.bounds v.1

theorem reserved {q : Request} (v : Valid q) (h : fits q) :
    reservation q = .reserved q.used
      ⟨q.used + q.message.total,if q.transport then q.raw else q.used + q.message.total⟩ := by
  have u : q.used ≤ NoiseOut.capacity := v.2.usedWithin
  unfold fits at h
  unfold reservation NoiseOut.reserve
  rw [(size v).1, if_pos (show q.lengths.used + q.message.total ≤ NoiseOut.capacity from
    (by change q.used + _ ≤ _; omega))]
  rfl

theorem rejected {q : Request} (v : Valid q) (h : ¬fits q) :
    reservation q = .full := by
  unfold reservation
  rw [(size v).1]
  exact NoiseOut.shortage _ _ _ v.2 (Nat.lt_of_not_ge h)

theorem success {q : Request} (v : Valid q) (h : fits q) : status q = 0 := by
  rw [status, reserved v h]

theorem full {q : Request} (v : Valid q) (h : ¬ fits q) : status q = 1 := by
  rw [status, rejected v h]

theorem bounded {q : Request} (v : Valid q) (h : fits q) :
    q.used + q.message.total ≤ 768 := by
  have u := v.2.usedWithin
  simp only [fits, NoiseOut.capacity, Request.lengths] at h u
  omega

theorem addr_add (p : Word) (j k : Nat) : address (address p j) k = address p (j+k) := by
  simp [address, BitVec.add_assoc, BitVec.ofNat_add]

theorem addr_inj {p : Word} {i j : Nat} (a : i < 2^64) (b : j < 2^64) :
    address p i = address p j ↔ i = j := by
  constructor
  · intro eq
    have e' : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by unfold address at eq; bv_omega
    have e := congrArg BitVec.toNat e'
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] using e
  · rintro rfl; rfl

variable {M : Type} (put : M → Word → Byte → M) (store : M → Word → Word → M)
    (get : M → Word → Byte) (load : M → Word → Word)

/-- Only accesses within the independently allocated staging object are required. -/
structure StageLaws (p : Word) : Prop where
  byte : ∀ m i j v, i < 144 → j < 144 →
    get (put m (address p i) v) (address p j) = if j = i then v else get m (address p j)
  storeHeader : ∀ m v, load (store m p v) p = v
  readBody : ∀ m j v, 8 ≤ j → j < 144 →
    get (store m p v) (address p j) = get m (address p j)
  readSize : ∀ m i v, 8 ≤ i → i < 144 → load (put m (address p i) v) p = load m p

variable {put store get load} {p : Word}

private theorem filled (laws : StageLaws put store get load p)
    (q : MsPut.Request) (start : Nat) (lo : 8 ≤ start) (m : M)
    (i n : Nat) (limit : start + i + n ≤ 144) :
    let out := MsPut.fill q put (address p start) i m n
    load out p = load m p ∧
    ∀ j < 144, get out (address p j) =
      if start+i ≤ j ∧ j < start+i+n then q.payload (j-start) else get m (address p j) := by
  induction n generalizing m i with
  | zero => simp [MsPut.fill]; intros; omega
  | succ n ih =>
    simp only [MsPut.fill, show address p start + MsPut.displacement i = address p (start+i)
      from addr_add _ _ _]
    obtain ⟨hdr,body⟩ := ih (put m (address p (start+i)) (q.payload i)) (i+1) (by omega)
    refine ⟨hdr.trans (laws.readSize _ _ _ (by omega) (by omega)),?_⟩
    intro j hj
    rw [body j hj,laws.byte _ _ _ _ (by omega) hj]
    split <;> split <;> try split
    all_goals first | rfl | omega | (congr 1; omega)

theorem staged (laws : StageLaws put store get load p) {q : Request} (v : Valid q) (m : M) :
    let out := MsPut.referenceLayout put store p q.message m
    load out p = BitVec.ofNat 64 q.message.total ∧
    ∀ i < q.message.total, get out (address p (8+i)) = payload q i := by
  rw [← MsPut.layout_eq put store p v.1]
  let r := q.message
  let a := put m (p+8) (BitVec.ofNat 8 r.length)
  let b := if r.short then a else put a (p+9) 1
  have total : r.count + r.width ≤ 136 := (size v).2
  have w : r.width = 1 ∨ r.width = 2 := by unfold MsPut.Request.width; split <;> simp
  obtain ⟨hdr, body⟩ := filled laws r (8+r.width) (by omega)
    (store b p (BitVec.ofNat 64 r.total)) 0 r.count (by omega)
  refine ⟨hdr.trans (laws.storeHeader _ _),?_⟩
  intro i hi
  change i < r.count + r.width at hi
  refine (body (8+i) (by omega)).trans ?_
  change _ = (MsPut.reference r)[i]?.getD 0
  rw [MsPut.contents v.1]
  change _ = (MsPut.prefixBytes r.length ++ r.bytes)[i]?.getD 0
  by_cases h : r.width ≤ i
  · rw [if_pos (by omega),List.getElem?_append_right]
    · have l : (MsPut.prefixBytes r.length).length = r.width := by
        simp [MsPut.prefixBytes, MsPut.Request.width, MsPut.Request.short]; split <;> simp
      rw [l, show 8+i-(8+r.width) = i-r.width by omega]; rfl
    · simpa [MsPut.prefixBytes,MsPut.Request.width,MsPut.Request.short,
        apply_ite List.length] using h
  rw [if_neg (by omega),laws.readBody _ _ _ (by omega) (by omega)]
  have b8 : address p 8 = p+8 := rfl
  have b9 : address p 9 = p+9 := rfl
  have first : get a (address p 8) = BitVec.ofNat 8 r.length := by
    unfold a; rw [← b8,laws.byte _ 8 8 _ (by decide) (by decide), if_pos rfl]
  by_cases small : r.short
  · have e : r.width = 1 := if_pos small
    have z : i = 0 := by omega
    subst i
    simp only [b,if_pos small,first,MsPut.prefixBytes,if_pos (show r.length < 128 from small)]
    rfl
  · unfold b
    rw [if_neg small,← b9,laws.byte _ 9 _ _ (by decide) (by omega)]
    have indices : i = 0 ∨ i = 1 := by omega
    rcases indices with rfl|rfl <;>
      simp [MsPut.prefixBytes, show ¬r.length < 128 from small, first]

end Libp2p.ConnOut
