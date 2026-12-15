import Requirements.GSAlloc
namespace Libp2p.GSAlloc
set_option maxHeartbeats 1800000
variable {q : Request} {k t p n : Nat}

theorem capacity (v : Valid q) : q.capacity ≤ 2^40 :=
  Nat.pow_le_pow_right (by decide) v.upper

theorem fits_mono (h : fits q k) (le : k ≤ t) : fits q t :=
  Nat.le_trans h (Nat.pow_le_pow_right (by decide) le)

theorem search_correct (v : Valid q) (lo : 6 ≤ t) (le : t ≤ k) (fit : fits q t)
    (small : ∀ j, 6 ≤ j → j < t → ¬fits q j)
    (empty : ∀ j, t ≤ j → j < k → q.first j = none)
    (lim : k+n = q.top)
    (eq : reference q = (search q t k n).flatMap (edits q)) : Outcome q := by
  induction n generalizing k with
  | zero =>
    rw [search] at eq
    cases h : q.first k with
    | none =>
      rw [h] at eq
      refine .inl ⟨?_,eq⟩
      rintro j pos ⟨hj,ju,fj,free⟩
      by_cases ht : j < t
      · exact small j hj ht fj
      by_cases jk : j < k
      · rw [empty j (by omega) jk] at free
        contradiction
      have : j = k := by omega
      rw [this,h] at free
      contradiction
    | some pos =>
      rw [h] at eq
      have space := (v.free k (by omega) (by omega) pos h).2.1
      have pow : 2^t ≤ 2^k := Nat.pow_le_pow_right (by decide) le
      exact .inr ⟨k,pos,t,⟨by omega,by omega,fits_mono fit le,h⟩,lo,le,fit,small,empty,by omega,eq⟩
  | succ n ih =>
    rw [search] at eq
    cases h : q.first k with
    | none =>
      rw [h] at eq
      refine ih (k:=k+1) (by omega) ?_ (by omega) eq
      intro j jt jk
      by_cases same : j = k
      · rw [same,h]
      exact empty j jt (by omega)
    | some pos =>
      rw [h] at eq
      have space := (v.free k (by omega) (by omega) pos h).2.1
      have pow : 2^t ≤ 2^k := Nat.pow_le_pow_right (by decide) le
      exact .inr ⟨k,pos,t,⟨by omega,by omega,fits_mono fit le,h⟩,lo,le,fit,small,empty,by omega,eq⟩

theorem choose_correct (v : Valid q) (lo : 6 ≤ k)
    (small : ∀ j, 6 ≤ j → j < k → ¬fits q j) (lim : k+n = q.top+1)
    (eq : reference q = (choose q k n).flatMap (edits q)) : Outcome q := by
  induction n generalizing k with
  | zero =>
    refine .inl ⟨?_,eq⟩
    rintro j pos ⟨hj,ju,fj,_⟩
    exact small j hj (by omega) fj
  | succ n ih =>
    rw [choose] at eq
    split at eq
    · rename_i h
      exact search_correct (n:=n) v lo (Nat.le_refl _) h small (by intros;omega) (by omega) eq
    · rename_i h
      refine ih (k:=k+1) (by omega) ?_ (by omega) eq
      intro j hj lt
      by_cases same : j = k
      · exact same.symm ▸ h
      exact small j hj (by omega)

theorem outcome (v : Valid q) : Outcome q := by
  have := v.lower
  exact choose_correct (k:=6) (n:=q.top+1-6) v (by decide) (by intros;omega) (by omega) rfl

inductive Phase where
  | entry
  | sizing (k : Nat)
  | seeking (target k : Nat)
  | selected (target k pos : Nat)
  | splitting (target k pos : Nat)
  | done

inductive Legal (q : Request) : Phase → Action → Phase → Prop where
  | start : Legal q .entry .start (.sizing 6)
  | large : Legal q (.sizing (q.top+1)) .tooLarge .done
  | grow {k : Nat} (lo : 6 ≤ k) (hi : k ≤ q.top) (h : ¬fits q k) :
    Legal q (.sizing k) (.grow k) (.sizing (k+1))
  | ready {k : Nat} (lo : 6 ≤ k) (hi : k ≤ q.top) (h : fits q k) :
    Legal q (.sizing k) (.ready k) (.seeking k k)
  | advance {t k : Nat} (lo : 6 ≤ t) (le : t ≤ k) (hi : k < q.top) (h : q.first k = none) :
    Legal q (.seeking t k) (.advance k) (.seeking t (k+1))
  | exhausted {t : Nat} (lo : 6 ≤ t) (le : t ≤ q.top) (h : q.first q.top = none) :
    Legal q (.seeking t q.top) (.exhausted q.top) .done
  | take {t k p : Nat} (lo : 6 ≤ t) (le : t ≤ k) (hi : k ≤ q.top) (h : q.first k = some p) :
    Legal q (.seeking t k) (.take k p) (.selected t k p)
  | init {t k p : Nat} (block : Block q k p) :
    Legal q (.selected t k p) (.init p) (.splitting t k p)
  | split {t k p : Nat} (lo : 6 ≤ t) (le : t ≤ k) (block : Block q (k+1) p) :
    Legal q (.splitting t (k+1) p) (.split k p) (.splitting t k p)
  | finish {k p : Nat} (block : Block q k p) : Legal q (.splitting k k p) (.finish k p) .done

inductive Path (q : Request) : Phase → List Action → Prop where
  | done : Path q .done []
  | cons {a b x xs} (step : Legal q a x b) (rest : Path q b xs) : Path q a (x::xs)

theorem lowerBlock (block : Block q (k+1) p) (lo : 6 ≤ k) : Block q k p := by
  obtain ⟨_,top,align,bound⟩ := block
  rw [Nat.pow_succ] at bound
  exact ⟨lo,by omega,align,by omega⟩

theorem divide_path (lo : 6 ≤ t) (block : Block q (t+n) p) :
    Path q (.splitting t (t+n) p) (divide t p n) := by
  induction n with
  | zero => exact .cons (.finish block) .done
  | succ n ih =>
    exact .cons (.split (k:=t+n) lo (by omega) block) (ih (lowerBlock block (by omega)))

theorem take_path (v : Valid q) (lo : 6 ≤ t) (le : t ≤ k) (hi : k ≤ q.top)
    (h : q.first k = some p) :
    Path q (.seeking t k) (.take k p :: .init p :: divide t p (k-t)) := by
  refine .cons (.take lo le hi h) ?_
  have block := (v.free k (by omega) hi p h).1
  have eq := Nat.add_sub_of_le le
  have path := divide_path (q:=q) (p:=p) (n:=k-t) lo (by rw [eq];exact block)
  rw [eq] at path
  exact .cons (.init block) path

theorem search_path (v : Valid q) (lo : 6 ≤ t) (le : t ≤ k) (lim : k+n = q.top) :
    Path q (.seeking t k) (search q t k n) := by
  induction n generalizing k with
  | zero =>
    have same : k = q.top := by omega
    subst k
    rw [search]
    split
    · exact take_path v lo le (by omega) (by assumption)
    · exact .cons (.exhausted lo le (by assumption)) .done
  | succ n ih =>
    rw [search]
    split
    · exact take_path v lo le (by omega) (by assumption)
    · exact .cons (.advance lo le (by omega) (by assumption)) (ih (by omega) (by omega))

theorem choose_path (v : Valid q) (lo : 6 ≤ k) (lim : k+n = q.top+1) :
    Path q (.sizing k) (choose q k n) := by
  induction n generalizing k with
  | zero =>
    have same : k = q.top+1 := by omega
    subst k
    exact .cons .large .done
  | succ n ih =>
    rw [choose]
    split
    · exact .cons (.ready lo (by omega) (by assumption)) (search_path v lo (by omega) (by omega))
    · exact .cons (.grow lo (by omega) (by assumption)) (ih (by omega) (by omega))

theorem plan_path (v : Valid q) : Path q .entry (plan q) := by
  have := v.lower
  exact .cons .start (choose_path v (by decide) (by omega))

def budget (q : Request) : Phase → Nat
  | .entry => 130
  | .sizing k => 90 + (q.top+1-k)
  | .seeking _ k => 45 + (q.top-k)
  | .selected _ k _ => k+2
  | .splitting _ k _ => k+1
  | .done => 0

theorem length_bound (v : Valid q) {a xs} (path : Path q a xs) : xs.length ≤ budget q a := by
  have hi := v.upper
  induction path with
  | done => exact Nat.le_refl _
  | cons step _ ih =>
    rw [List.length_cons]
    cases step <;> simp only [budget] at ih ⊢ <;> try omega
    all_goals unfold Block at *; omega

end Libp2p.GSAlloc
