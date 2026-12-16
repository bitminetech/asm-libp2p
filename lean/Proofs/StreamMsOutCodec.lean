import Proofs.StreamMsOutReference

namespace Libp2p.StreamMsOut
open MsPut (fill dest displacement)
set_option maxHeartbeats 900000

/-- Laws for the encoder's fixed 144-byte destination in each ISA memory model. -/
structure Buffer (M : Type) (a : Word) where
  load : M → Word → Word
  get : M → Word → Byte
  store : M → Word → Word → M
  put : M → Word → Byte → M
  wordSelf : ∀ m v, load (store m a v) a = v
  byteKeep : ∀ m v j, 8 ≤ j → j < 144 → get (store m a v) (a+word j) = get m (a+word j)
  wordKeep : ∀ m i v, 8 ≤ i → i < 144 → load (put m (a+word i) v) a = load m a
  byteStep : ∀ m i v j, 8 ≤ i → i < 144 → 8 ≤ j → j < 144 →
    get (put m (a+word i) v) (a+word j) = if i = j then v else get m (a+word j)

variable {M : Type} {a : Word} {q : MsPut.Request}

def Filled (r : Buffer M a) (q : MsPut.Request) (m : M) (n : Nat) :=
  r.load m a = word q.total ∧ ∀ j < n, r.get m (a+word (8+j)) = (MsPut.reference q)[j]?.getD 0

theorem width (q : MsPut.Request) : 1 ≤ q.width ∧ q.width ≤ 2 := by
  unfold MsPut.Request.width; split <;> decide

theorem start (r : Buffer M a) (v : MsPut.Valid q) (m : M) :
    let x := r.put m (a+8) (BitVec.ofNat 8 q.length)
    let y := if q.short then x else r.put x (a+9) 1
    Filled r q (r.store y a (word q.total)) q.width := by
  dsimp only
  refine ⟨r.wordSelf _ _, ?_⟩
  intro j hj
  have := width q
  rw [r.byteKeep _ _ _ (by omega) (by omega),MsPut.contents v]
  by_cases h : q.short
  · rw [if_pos h]
    have z : j = 0 := by simp [MsPut.Request.width,h] at hj; omega
    subst j
    erw [r.byteStep _ 8 _ 8 (by decide) (by decide) (by decide) (by decide)]
    change q.length < 128 at h
    simp [MsPut.prefixBytes,h]
  · rw [if_neg h]
    erw [r.byteStep _ 9 _ (8+j) (by decide) (by decide) (by omega) (by omega)]
    have z : j = 0 ∨ j = 1 := by omega
    change ¬q.length < 128 at h
    rcases z with rfl | rfl
    · erw [r.byteStep _ 8 _ 8 (by decide) (by decide) (by decide) (by decide)]
      simp [MsPut.prefixBytes,h]
    · simp [MsPut.prefixBytes,h]

theorem push (r : Buffer M a) {m : M} {i : Nat} (hi : i < q.count) (v : MsPut.Valid q)
    (f : Filled r q m (q.width+i)) :
    Filled r q (r.put m (dest a q+displacement i) (q.payload i))
      (q.width+i+1) := by
  have := width q
  have len := v.size
  have addr : dest a q + displacement i = a+word (8+(q.width+i)) := by
    simp [dest,displacement,word,BitVec.ofNat_add,BitVec.add_assoc]
  rw [addr]
  refine ⟨(r.wordKeep _ _ _ (by omega) (by omega)).trans f.1,?_⟩
  intro j hj
  rw [r.byteStep _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
  by_cases h : j < q.width+i
  · rw [if_neg (by omega)]; exact f.2 j h
  have hj' : j = q.width+i := by omega
  subst j
  rw [if_pos rfl,MsPut.contents v]
  have eq : (MsPut.prefixBytes q.length).length = q.width := by
    simp [MsPut.prefixBytes,MsPut.Request.width,MsPut.Request.short]
    split <;> rfl
  rw [List.getElem?_append_right (by omega),eq,Nat.add_sub_cancel_left]
  rfl

theorem rest (r : Buffer M a) (v : MsPut.Valid q)
    (i n : Nat) (h : i+n = q.count) (m : M) (f : Filled r q m (q.width+i)) :
    Filled r q (fill q r.put (dest a q) i m n) q.total := by
  induction n generalizing i m with
  | zero =>
    rw [MsPut.fill,show q.total = q.width+i from by unfold MsPut.Request.total MsPut.Request.length; omega]
    exact f
  | succ n ih =>
    have p := push r (i:=i) (by omega) v f
    rw [Nat.add_assoc] at p
    rw [MsPut.fill]
    exact ih (i+1) (by omega) _ p

theorem readback (r : Buffer M a) (v : MsPut.Valid q) (m : M) :
    let n := MsPut.referenceLayout r.put r.store a q m
    r.load n a = word (MsPut.reference q).length ∧
    ∀ i (hi : i < (MsPut.reference q).length), r.get n (a+8+word i) = (MsPut.reference q)[i] := by
  rw [←MsPut.layout_eq _ _ _ v]
  have f := rest r v 0 q.count (Nat.zero_add _) _ (start r v m)
  dsimp only
  refine ⟨by rw [(MsPut.bounds v).1]; exact f.1,?_⟩
  intro i hi
  have g := f.2 i (by rw [←(MsPut.bounds v).1]; exact hi)
  rw [List.getElem?_eq_getElem hi] at g
  simpa only [word, BitVec.ofNat_add, BitVec.add_assoc, Option.getD_some,MsPut.layout] using g

end Libp2p.StreamMsOut
