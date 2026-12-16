import Proofs.StreamNewReference
namespace Libp2p.StreamNew
variable {M : Type} {q : Request} {p out : Word}

set_option maxRecDepth 8000

theorem ownerIndex (v : Valid q) :
    (((conn q - word q.connections) * 0x1b1fb1fb2#64).extractLsb' 5 32).setWidth 64 =
      word q.owner := by
  let index := q.owner
  have bound : index < 2^32 := v.owner
  have offsetWord : conn q = word q.connections + BitVec.ofNat 64 (index * 1680) := by
    rw [conn,word,BitVec.ofNat_add]
  have congruence : BitVec.ofNat 37 (1680 * 0x1b1fb1fb2) = 32#37 := by decide +kernel
  have low :
      (BitVec.ofNat 64 (index * 1680) * 0x1b1fb1fb2#64).setWidth 37 =
        BitVec.ofNat 37 (32 * index) := by
    rw [← BitVec.ofNat_mul, BitVec.setWidth_ofNat_of_le (by decide : 37 ≤ 64),
      Nat.mul_assoc, BitVec.ofNat_mul, congruence, Nat.mul_comm 32, BitVec.ofNat_mul]
  rw [offsetWord, BitVec.add_comm, BitVec.add_sub_cancel]
  have take (word : BitVec 64) : word.extractLsb' 5 32 =
      (word.setWidth 37).extractLsb' 5 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro bit within
    have inLow : 5 + bit < 37 := by omega
    simp [within, inLow]
  rw [take, low]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 32 * index < 2^37 by omega), Nat.shiftRight_eq_div_pow]
  simp only [show (2^5 : Nat) = 32 by decide, Nat.mul_div_cancel_left _ (by decide : 0 < 32)]
  rw [Nat.mod_eq_of_lt bound, BitVec.toNat_ofNat]

theorem extentMin (v : Valid q) : 2008 ≤ q.extent := by
  have := v.start
  have := v.before
  have := v.storage
  omega

theorem range (v : Valid q) (nz : slot q ≠ 0) :
    q.streams.offset ≤ (slot q).toNat ∧ (slot q).toNat + 368 ≤ q.extent := by
  have a := inside nz
  rw [available (room v nz)] at a
  obtain ⟨i,hi,h⟩ := a
  rw [h,(row v i hi).1]
  exact ⟨Nat.le_add_right _ _,(row v i hi).2⟩

theorem ownerRange (v : Valid q) :
    2008 ≤ (conn q).toNat ∧ (conn q).toNat+1680 ≤ q.streams.offset := by
  have := v.start
  have := v.before
  have := v.table.2.2.2.2
  rw [conn,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem previousRange (v : Valid q) (h : q.head ≠ -1) :
    q.streams.offset ≤ (previous q).toNat ∧ (previous q).toNat+368 ≤ q.extent := by
  have hi := (v.head.resolve_left h).1
  have eq : previous q = AllocSlot.atIndex q.streams q.head.toNat := by
    rw [previous,AllocSlot.atIndex,stride v,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.ofNat_toNat]
    simp [word]
  rw [eq,(row v _ hi).1]
  exact ⟨Nat.le_add_right _ _,(row v _ hi).2⟩

theorem tablePayload (v : Valid q) : q.table.payload = 45 := v.layout

theorem clearKeeps (store : M → Word → Word → M) (P : M → Prop)
    (row : Word) (m : M) (n : Nat) (hm : P m)
    (step : ∀ m i, P m → 0 < i → i ≤ n → P (store m (row+word (8*i)) 0)) :
    P (AllocSlot.clear store row m n) := by
  induction n generalizing row m with
  | zero => exact hm
  | succ n ih =>
    apply ih _ _ (step _ 1 hm (by decide) (by omega))
    intro m i hp _ hi
    have h := step m (i+1) hp (by omega) (by omega)
    rw [Nat.mul_succ,Nat.add_comm (8*i),word,BitVec.ofNat_add,← BitVec.add_assoc] at h
    exact h

theorem reserveKeeps (store : M → Word → Word → M) (P : M → Prop)
    (m : M) (hm : P m)
    (install : slot q ≠ 0 → P (store m (p+slot q) (header q)))
    (step : slot q ≠ 0 → ∀ m i, P m → 0 < i → i ≤ q.table.payload →
      P (store m (p+slot q+word (8*i)) 0))
    (result : ∀ m, P m → P (store m out (slot q)))
    (v : Valid q) : P (AllocSlot.reference store p out q.table m) := by
  unfold AllocSlot.reference
  change P (match selection q with
    | none => store m out 0
    | some (off,w) => AllocSlot.allocate store p out q.table m off w)
  cases e : selection q with
  | none =>
    have zero := (empty v).mpr e
    simpa only [zero] using result m hm
  | some pair =>
    obtain ⟨a,w⟩ := pair
    have nz : slot q ≠ 0 := fun h => by have := (empty v).mp h; simp [e] at this
    have h := result _ (clearKeeps store P _ _ _ (install nz) (step nz))
    simpa only [slot,header,e,Option.getD_some] using h

theorem reserveOut (store : M → Word → Word → M) (load : M → Word → Word)
    (get : ∀ m w, load (store m out w) out = w) (m : M) :
    load (AllocSlot.reference store p out q.table m) out = slot q := by
  unfold AllocSlot.reference slot selection word
  cases e : AllocSlot.vacancy q.table (BitVec.ofNat 64 q.table.offset) q.table.heads <;> simp [AllocSlot.allocate,get]

end Libp2p.StreamNew
