import Models.CtlPruneBytes
import Proofs.CtlPruneInput

namespace Libp2p.CtlPrune
variable {a : Args} {q : Request} {i j : Nat}

theorem byteBound (g : Geometry a) (ok : usable a.q) (lt : j < (fields a.q).size.toNat) :
    (fields a.q).start + j < a.q.input.length := by
  have safe : Safe a.q (fields a.q) := parseSafe g.input (Nat.zero_le _) (initialSafe _) _
  have := safe ok
  omega

theorem wordNe {i j : Nat} (hi : i < 2^64) (hj : j < 2^64) (ne : i ≠ j) :
    word i ≠ word j := by
  intro eq
  have := congrArg BitVec.toNat eq
  simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at this
  contradiction

theorem sizeWord (h : i = (fields q).size.toNat) : word i = (fields q).size := by
  simp [h,word]

theorem sizeNe (lo : i < 2^64) (h : i ≠ (fields q).size.toNat) :
    word i ≠ (fields q).size := by
  have := wordNe lo (fields q).size.isLt h
  simpa [word] using this

theorem cellNext (a : Args) (i : Nat) : a.cell i + 64 = a.cell (i+1) := by
  simp only [Args.cell,Nat.mul_succ,word,BitVec.ofNat_add,BitVec.add_assoc];rfl

theorem topicNext (a : Args) (i : Nat) : a.topic i + 456 = a.topic (i+1) := by
  simp only [Args.topic,Nat.mul_succ,word,BitVec.ofNat_add,BitVec.add_assoc];rfl

theorem countDown (g : Geometry a) (h : i < a.q.count) : word (a.q.count-i) ≠ 0#64 := by
  exact wordNe (i:=a.q.count-i) (j:=0) (by have := g.count;omega) (by decide) (by omega)

theorem countStep (q : Request) (h : i < q.count) :
    word (q.count-i) - 1 = word (q.count-(i+1)) := by
  have eq : q.count-i = q.count-(i+1)+1 := by omega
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

theorem byteSpec (lt : j < (fields q).size.toNat) :
    ((name q)[j]?.getD 0).toBitVec = inputByte q j := by
  simp only [name,List.getElem?_take,if_pos lt,List.getElem?_drop,inputByte,PbNext.byteAt]

theorem differentName (lt : j < (fields q).size.toNat) (ne : inputByte q j ≠ rowByte q i j) :
    (q.row i).name ≠ name q := by
  intro eq
  apply ne
  rw [← byteSpec lt,rowByte,eq]

theorem sameName (v : PbNext.Valid q.toRequest) (ok : usable q)
    (size : (q.row i).name.length = (fields q).size.toNat)
    (h : EqualPrefix q i (fields q).size.toNat) : (q.row i).name = name q := by
  apply List.ext_getElem (size.trans (nameLength v ok).symm)
  intro j lo hi
  have small : j < (fields q).size.toNat := by omega
  have eq := (h j small).symm.trans (byteSpec small).symm
  simp only [rowByte,List.getElem?_eq_getElem lo,List.getElem?_eq_getElem hi,Option.getD_some] at eq
  exact UInt8.toBitVec_inj.mp eq

end Libp2p.CtlPrune
