import Proofs.StreamMsProtoReference

namespace Libp2p.StreamMsProto
open MsProtoPut (fill dest displacement)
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

variable {M : Type} {a : Word} {q : MsProtoPut.Request}

def Filled (r : Buffer M a) (q : MsProtoPut.Request) (m : M) (n : Nat) :=
  r.load m a = word q.total ∧ ∀ j < n, r.get m (a+word (8+j)) = (MsProtoPut.reference q)[j]?.getD 0

theorem width (q : MsProtoPut.Request) : 1 ≤ q.width ∧ q.width ≤ 2 := by
  unfold MsProtoPut.Request.width; split <;> decide

theorem start (r : Buffer M a) (v : MsProtoPut.Valid q) (m : M) :
    let x := r.put m (a+8) (BitVec.ofNat 8 q.length)
    let y := if q.short then x else r.put x (a+9) 1
    Filled r q (r.store y a (word q.total)) q.width := by
  dsimp only
  refine ⟨r.wordSelf _ _, ?_⟩
  intro j hj
  have := width q
  rw [r.byteKeep _ _ _ (by omega) (by omega),MsProtoPut.contents v]
  by_cases h : q.short
  · rw [if_pos h]
    have z : j = 0 := by simp [MsProtoPut.Request.width,h] at hj; omega
    subst j
    erw [r.byteStep _ 8 _ 8 (by decide) (by decide) (by decide) (by decide)]
    change q.length < 128 at h
    simp [MsProtoPut.prefixBytes,h]
  · rw [if_neg h]
    erw [r.byteStep _ 9 _ (8+j) (by decide) (by decide) (by omega) (by omega)]
    have z : j = 0 ∨ j = 1 := by omega
    change ¬q.length < 128 at h
    rcases z with rfl | rfl
    · erw [r.byteStep _ 8 _ 8 (by decide) (by decide) (by decide) (by decide)]
      simp [MsProtoPut.prefixBytes,h]
    · simp [MsProtoPut.prefixBytes,h]

theorem push (r : Buffer M a) {m : M} {i : Nat} (hi : i ≤ q.count) (v : MsProtoPut.Valid q)
    (f : Filled r q m (q.width+i)) :
    Filled r q (r.put m (dest a q+displacement i) (if i = q.count then 10 else q.payload i))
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
  rw [if_pos rfl,MsProtoPut.contents v,List.append_assoc]
  have eq : (MsProtoPut.prefixBytes q.length).length = q.width := by
    simp [MsProtoPut.prefixBytes,MsProtoPut.Request.width,MsProtoPut.Request.short]
    split <;> rfl
  rw [List.getElem?_append_right (by omega),eq,Nat.add_sub_cancel_left]
  split
  · rename_i h
    rw [List.getElem?_append_right (by change q.count ≤ i; omega)]
    rw [h,MsProtoPut.Request.count,Nat.sub_self]; rfl
  · rw [List.getElem?_append_left (show i < q.count by omega)]
    rfl

theorem rest (r : Buffer M a) (v : MsProtoPut.Valid q)
    (i n : Nat) (h : i+n = q.count) (m : M) (f : Filled r q m (q.width+i)) :
    Filled r q (fill q r.put (dest a q) i m n) q.total := by
  induction n generalizing i m with
  | zero =>
    have p := push r (i:=i) (by omega) v f
    rw [if_pos (by omega)] at p
    rw [fill,show q.total = q.width+i+1 from by unfold MsProtoPut.Request.total MsProtoPut.Request.length; omega]
    exact p
  | succ n ih =>
    have p := push r (i:=i) (by omega) v f
    rw [if_neg (by omega),Nat.add_assoc] at p
    rw [fill]
    exact ih (i+1) (by omega) _ p

theorem readback (r : Buffer M a) (v : MsProtoPut.Valid q) (m : M) :
    let n := MsProtoPut.referenceLayout r.put r.store a q m
    r.load n a = word (MsProtoPut.reference q).length ∧
    ∀ i (hi : i < (MsProtoPut.reference q).length), r.get n (a+8+word i) = (MsProtoPut.reference q)[i] := by
  rw [←MsProtoPut.layout_eq _ _ _ v]
  have f := rest r v 0 q.count (Nat.zero_add _) _ (start r v m)
  dsimp only
  refine ⟨by rw [(MsProtoPut.bounds v).1]; exact f.1,?_⟩
  intro i hi
  have g := f.2 i (by rw [←(MsProtoPut.bounds v).1]; exact hi)
  rw [List.getElem?_eq_getElem hi] at g
  simpa only [word, BitVec.ofNat_add, BitVec.add_assoc, Option.getD_some,MsProtoPut.layout] using g

end Libp2p.StreamMsProto
