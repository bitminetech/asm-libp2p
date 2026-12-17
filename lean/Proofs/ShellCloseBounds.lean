import Reference.ShellClose

namespace Libp2p.ShellClose

def Fits (c : Word) (len : Nat) (a : Word) (n : Nat) : Prop :=
  ∃ i, i + n ≤ len ∧ a = c + word i

/-- A cursor on a non-empty suffix, with the hole for the four header words
    accounted for only while there are listeners left. -/
def Span (c : Word) (len : Nat) (p d : Word) (n : Nat) :=
  if d = 0 then
    n ≤ 24 ∧ 264 ≤ len ∧
    p = c + word (264 - (8*n + if 20 < n then 32 else 0))
  else 32 ≤ d.toNat ∧ ∃ i, 264 ≤ i ∧ i+n*d.toNat ≤ len ∧ p = c+word i

variable {c p d : Word} {len n : Nat}

theorem Span.head (h : Span c len p d (n+1)) : Fits c len p 8 := by
  unfold Span at h
  split at h
  · obtain ⟨hn,hl,rfl⟩ := h
    exact ⟨_,by split <;> omega,rfl⟩
  · obtain ⟨hd,i,_,hi,rfl⟩ := h
    rw [Nat.succ_mul] at hi
    exact ⟨i,by omega,rfl⟩

theorem Span.state (h : Span c len p d (n+1)) (hd : d ≠ 0) : Fits c len (p+16) 8 := by
  rw [Span, if_neg hd] at h
  obtain ⟨lower,i,_,hi,rfl⟩ := h
  rw [Nat.succ_mul] at hi
  exact ⟨i+16,by omega,by simp [word, BitVec.ofNat_add, BitVec.add_assoc]⟩

theorem Span.tail (h : Span c len p d (n+1)) : Span c len (advance p d (n+1)) d n := by
  by_cases hd : d = 0
  · subst d
    simp only [Span,advance,if_true] at *
    obtain ⟨hn,hl,rfl⟩ := h
    refine ⟨by omega,hl,?_⟩
    by_cases gap : n+1 = 21
    · have : n = 20 := by omega
      subst n
      simp [BitVec.add_assoc,word]
    rw [if_neg gap]
    have off : 264 - (8*(n+1) + if 20 < n+1 then 32 else 0) + 8 =
        264 - (8*n + if 20 < n then 32 else 0) := by split <;> split <;> omega
    rw [← off, word, BitVec.ofNat_add]
    simp [BitVec.add_assoc]
  · simp only [Span,advance,if_neg hd] at *
    obtain ⟨lower,i,lo,hi,rfl⟩ := h
    rw [Nat.succ_mul] at hi
    exact ⟨lower,i+d.toNat,by omega,by omega,by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩

end Libp2p.ShellClose
