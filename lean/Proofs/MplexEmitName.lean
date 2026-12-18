import Proofs.MplexEmitDigits

namespace Libp2p.MplexEmit

theorem nameIndex (q : Request) (m : Word) {j : Nat} (hj : j < (name q).length) :
    ∃ i < (digits q.id 20).length, m+word (name q).length-1-word j = m+word i ∧
      (name q)[j]! = (digits q.id 20)[i]! := by
  simp only [name,List.length_reverse] at hj ⊢
  refine ⟨(digits q.id 20).length-1-j,by omega,?_,?_⟩
  · rw [show (digits q.id 20).length-1-j = (digits q.id 20).length-(j+1) by omega]
    have eq : word (digits q.id 20).length =
        word ((digits q.id 20).length-(j+1))+word (j+1) := by
      unfold word
      rw [← BitVec.ofNat_add,Nat.sub_add_cancel (by omega)]
    rw [eq]
    simp [word,BitVec.ofNat_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rw [← BitVec.sub_eq_add_neg,BitVec.sub_self]
  · rw [List.getElem!_eq_getElem?_getD,List.getElem?_reverse hj,List.getElem!_eq_getElem?_getD]

end Libp2p.MplexEmit
