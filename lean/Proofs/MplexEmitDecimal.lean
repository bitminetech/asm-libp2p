import Proofs.MplexEmitDigits

namespace Libp2p.MplexEmit

def decimal (v : Word) := (v % 10 + 48).setWidth 8

theorem byteOffset (d : Word) {i j : Nat} (lt : i < j) (hi : j < 32) :
    d+word i ≠ d+word j := by
  rw [Ne,BitVec.add_right_inj]
  intro eq
  have h := congrArg BitVec.toNat eq
  simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show j < 2^64 by omega)] at h
  omega

theorem decimalRun {S : Type} (inv : Bool → Nat → Word → S → Prop)
    (readDigit : S → Nat → BitVec 8) (run : Word → Nat → Nat → S → S → Prop)
    (step : ∀ a i v t, i < 20 → inv false i v t →
      ∃ u, run a i 1 t u ∧ inv (decide (v/10 = 0)) (i+1) (v/10) u ∧
        readDigit u i = decimal v ∧ ∀ j < i, readDigit u j = readDigit t j)
    (join : ∀ a i k t u w, run a i 1 t u → run (a+1) (i+1) k u w → run a i (k+1) t w)
    (k : Nat) (a : Word) (i : Nat) (v : Word) (t : S)
    (cap : i+k+1 ≤ 20) (limit : v.toNat < 10^(k+1)) (start : inv false i v t) :
    let xs := digits v (k+1)
    ∃ u, run a i xs.length t u ∧ inv true (i+xs.length) 0 u ∧
      (∀ j < xs.length, readDigit u (i+j) = xs[j]!) ∧
      ∀ j < i, readDigit u j = readDigit t j := by
  induction k using Nat.strongRecOn generalizing a i v t with
  | ind k ih =>
    obtain ⟨u,one,next,value,kept⟩ := step a i v t (by omega) start
    dsimp only
    rw [digits]
    by_cases hz : v/10 = 0
    · simp only [hz,if_true,List.length_cons,List.length_nil,Nat.zero_add] at next ⊢
      simp only [decide_true] at next
      refine ⟨u,one,next,?_,kept⟩
      intro j hj
      have : j = 0 := by omega
      subst j
      simpa [decimal] using value
    · have more := decimalMore limit hz
      cases k with
      | zero => omega
      | succ k =>
        simp only [decide_eq_false hz] at next
        obtain ⟨w,tail,last,values,old⟩ :=
          ih k (by omega) (a+1) (i+1) (v/10) u (by omega) (decimalStep limit) next
        simp only [if_neg hz,List.length_cons]
        refine ⟨w,join _ _ _ _ _ _ one tail,?_,?_,fun j hj => (old j (by omega)).trans (kept j hj)⟩
        · rwa [show i+((digits (v/10) (k+1)).length+1) = i+1+(digits (v/10) (k+1)).length by omega]
        · intro j hj
          cases j with
          | zero => simpa [decimal] using (old i (by omega)).trans value
          | succ j =>
            rw [show i+(j+1) = i+1+j by omega]
            simpa using values j (by omega)

end Libp2p.MplexEmit
