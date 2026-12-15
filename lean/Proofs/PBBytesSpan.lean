import Proofs.PBBytesReference
namespace Libp2p.PBBytes

def Span (p : Word → Prop) (a : Word) (n : Nat) :=
  ∀ i < n, p (address a i)
variable {p : Word → Prop} {a : Word} {n : Nat}

theorem Span.first (h : Span p a n) (hn : 0 < n) : p a := by
  simpa [address,word] using h 0 hn

theorem Span.rest (h : Span p a n) {l : Nat} (hl : l+1 ≤ n) : Span p (a+1) l := by
  intro i hi
  rw [← add_succ]
  exact h _ (by omega)

theorem Span.slice (h : Span p a n) (i l : Nat) (hl : i+l ≤ n) :
    Span p (address a i) l := by
  intro j hj
  simpa only [address,word,BitVec.ofNat_add,BitVec.add_assoc] using h (i+j) (by omega)

theorem Contents.split {r : Word → Byte} {x : Byte} {xs : List Byte}
    (h : Contents r a (x::xs)) : r a = x ∧ Contents r (a+1) xs := by
  refine ⟨by simpa [address,word] using h 0 (by simp),?_⟩
  intro i hi
  rw [← add_succ]
  simpa using h (i+1) (by simpa using hi)

theorem countNear {q : Request} (h : Valid q) : q.count < 2^64 := by
  have := h.length
  unfold Request.total at this
  omega

theorem countNZ {n : Nat} (h : n+1 < 2^64) : word (n+1) ≠ 0 := by
  intro he
  have := congrArg BitVec.toNat he
  simp [word,Nat.mod_eq_of_lt h] at this

theorem countDec (n : Nat) : word (n+1) - 1 = word n := by
  simp [word,BitVec.ofNat_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

end Libp2p.PBBytes
