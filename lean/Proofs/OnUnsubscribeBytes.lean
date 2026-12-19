import Requirements.OnUnsubscribe

namespace Libp2p.OnUnsubscribe
variable {a : Args} {q : Request} {i j : Nat}

theorem wordNe {i j : Nat} (hi : i < 2^64) (hj : j < 2^64) (ne : i ≠ j) :
    word i ≠ word j := by
  intro eq
  have := congrArg BitVec.toNat eq
  simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at this
  contradiction

theorem topicNext (a : Args) (i : Nat) : a.topic i + 456 = a.topic (i+1) := by
  simp only [Args.topic,Nat.mul_succ,word,BitVec.ofNat_add,BitVec.add_assoc];rfl

theorem countDown (g : Geometry a) (h : i < a.q.count) : word (a.q.count - i) ≠ 0#64 := by
  exact wordNe (i:=a.q.count - i) (j:=0) (by have := g.count;omega) (by decide) (by omega)

theorem countStep (q : Request) (h : i < q.count) :
    word (q.count - i) - 1 = word (q.count-(i+1)) := by
  have eq : q.count - i = q.count-(i+1)+1 := by omega
  rw [eq,word,BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _

theorem indexStep (j : Nat) : word j + 1 = word (j+1) := by
  rw [word,BitVec.ofNat_add];rfl

theorem wideNe {a b : BitVec 8} (ne : a ≠ b) : a.setWidth 64 ≠ b.setWidth 64 := by
  intro eq
  have := congrArg (BitVec.setWidth 8) eq
  simp [BitVec.setWidth_setWidth_of_le] at this
  contradiction

def EqualPrefix (q : Request) (i j : Nat) :=
  ∀ k, k < j → inputByte q k = rowByte q i k

theorem EqualPrefix.step (h : EqualPrefix q i j) (eq : inputByte q j = rowByte q i j) :
    EqualPrefix q i (j+1) := by
  intro k hk
  by_cases he : k = j
  · subst k;exact eq
  exact h k (by omega)

theorem differentName (ne : inputByte q j ≠ rowByte q i j) :
    (q.topic i).name ≠ q.name := by
  intro eq
  apply ne
  rw [inputByte,rowByte,eq]

theorem sameName (size : (q.topic i).name.length = q.name.length)
    (h : EqualPrefix q i q.name.length) : (q.topic i).name = q.name := by
  apply List.ext_getElem size
  intro j lo hi
  have eq := (h j hi).symm
  simpa only [inputByte,rowByte,List.getElem?_eq_getElem lo,List.getElem?_eq_getElem hi,
    Option.getD_some] using eq

theorem lookupBound (n : Nat) (h : lookup q n j = some i) : j ≤ i ∧ i < j+n ∧ hit q i := by
  induction n generalizing j with
  | zero => simp [lookup] at h
  | succ n ih =>
    rw [lookup] at h
    split at h
    · cases h
      exact ⟨Nat.le_refl _,by omega,by assumption⟩
    · obtain ⟨a,b,c⟩ := ih h
      exact ⟨by omega,by omega,c⟩

theorem targetBound (h : target q = some i) : i < q.count := by
  have := (lookupBound q.count (j:=0) h).2.1
  omega

theorem cellNext (a : Args) (i j : Nat) : a.cell i j + a.stride = a.cell i (j+1) := by
  simp only [Args.cell,word,BitVec.ofNat_add,BitVec.add_mul,BitVec.one_mul,
    BitVec.add_assoc]

end Libp2p.OnUnsubscribe
