import Proofs.ConnNewReference
import Proofs.HeapAllocWords
namespace Libp2p.ConnNew
variable {M : Type} {q : Request} {p out : Word}

def HeapWord (q : Request) (i : Nat) :=
  HeapAlloc.Slot q.heap i ∧ ((1592 ≤ i ∧ i+8 ≤ 2008) ∨ q.heap.start ≤ i)

theorem metaWord (v : Valid q) {k : Nat} (le : k ≤ q.heap.top) : HeapWord q (HeapAlloc.head k) := by
  refine ⟨HeapAlloc.headSlot v.heap le,.inl ?_⟩
  have := v.heap.upper
  unfold HeapAlloc.head HeapFree.head
  omega

section Heap
open HeapAlloc
variable (store : M → Word → Word → M) (P : M → Prop)
    (v : Valid q) (step : ∀ m i x, P m → HeapWord q i → P (store m (p+word i) x))
include v step

theorem divideKeeps {t pos n : Nat} (lo : 6 ≤ t) (h : Block q.heap (t+n) pos)
    (m : M) (hm : P m) :
    P (applyEdits store p out m ((divide t pos n).flatMap (edits q.heap))) := by
  induction n generalizing m with
  | zero =>
    exact step _ 1976 _ (step _ _ _ hm
      ⟨(blockSlots v.heap h).1,.inr (by omega)⟩) ⟨usageSlot v.heap,.inl (by decide)⟩
  | succ n ih =>
    have upper := upperBlock (k:=t+n) h (show 6 ≤ t+n by omega)
    obtain ⟨a,b,c,_⟩ := blockSlots v.heap upper
    rw [divide,List.flatMap_cons,applyEdits,List.foldl_append]
    apply ih (lowerBlock h (by omega))
    exact step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _ hm
      (metaWord v upper.2.1)) ⟨a,.inr (Nat.le_add_right _ _)⟩) ⟨b,.inr (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩)
        ⟨c,.inr (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩

theorem heapKeeps (m : M) (hm : P (store m out (rx q))) :
    P (expected store p out q.heap m) := by
  unfold rx at hm
  unfold expected
  rcases HeapAlloc.outcome v.heap with ⟨_,e⟩ | ⟨k,pos,t,⟨lo,hi,_,f⟩,tl,le,_,_,_,_,e⟩
  · rw [e] at hm ⊢
    exact hm
  rw [e] at hm ⊢
  have free := v.heap.free k lo hi pos f
  have block : Block q.heap (t+(k-t)) pos := by rw [Nat.add_sub_of_le le]; exact free.1
  rw [applyEdits,List.foldl_append]
  apply divideKeeps store P v step tl block
  have first := step _ _ (HeapAlloc.link (q.heap.next pos)) hm (metaWord v hi)
  change P (store (store m out (word (payload q.heap pos))) (p+word (HeapAlloc.head k)) _) at first
  rw [edits,List.foldl_append]
  cases hn : q.heap.next pos with
  | none => rw [hn] at first; exact first
  | some x =>
    have sx := (blockSlots v.heap (free.2.2 x hn).1).2.2.1
    rw [hn] at first
    exact step _ _ _ first ⟨sx,.inr (by omega)⟩
end Heap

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

theorem reserveHead (store : M → Word → Word → M) (load : M → Word → Word)
    (m : M) (nz : slot q ≠ 0)
    (get : ∀ x, load (store m (p+slot q) x) (p+slot q) = x)
    (skip : ∀ n i, 0 < i → i ≤ q.table.payload →
      load (store n (p+slot q+word (8*i)) 0) (p+slot q) = load n (p+slot q))
    (keep : ∀ n, load (store n out (slot q)) (p+slot q) = load n (p+slot q)) :
    load (AllocSlot.reference store p out q.table m) (p+slot q) = header q := by
  let P := fun n => load n (p+slot q) = header q
  have h := clearKeeps store P (p+slot q) _ q.table.payload (get (header q))
    (fun n i hn lo hi => (skip n i lo hi).trans hn)
  have ans := (keep _).trans h
  unfold AllocSlot.reference
  change load (match selection q with
    | none => store m out 0
    | some (off,w) => AllocSlot.allocate store p out q.table m off w) _ = _
  cases e : selection q with
  | none => simp [slot,e] at nz
  | some pair =>
    obtain ⟨a,w⟩ := pair
    simp only [slot,header,e,Option.getD_some] at ans ⊢
    exact ans

end Libp2p.ConnNew
