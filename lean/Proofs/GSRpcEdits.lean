import Proofs.GSRpcWords
import Proofs.SeenFindTransport

namespace Libp2p.GSRpc
open GSAlloc (Slot edits divide Block blockSlots chunkSlots headSlot upperBlock lowerBlock usageSlot)
variable {q : Request}
set_option maxHeartbeats 1000000

def Slots (q : Request) (xs : List GSAlloc.Edit) :=
  ∀ e ∈ xs, ∃ i, e.1 = some i ∧ Slot q.heap i

theorem Slots.append {xs ys} (a : Slots q xs) (b : Slots q ys) : Slots q (xs++ys) :=
  fun e h => (List.mem_append.mp h).elim (a e) (b e)

theorem splitSlots (v : Valid q) {t pos n : Nat} (lo : 6 ≤ t) (b : Block q.heap (t+n) pos) :
    Slots q ((divide t pos n).flatMap (edits q.heap)) := by
  induction n with
  | zero =>
    have s := (blockSlots v.heap b).1
    simpa [Slots,divide,edits,GSAlloc.usage] using And.intro s (usageSlot v.heap)
  | succ n ih =>
    rw [divide,List.flatMap_cons]
    refine Slots.append ?_ (ih (lowerBlock b (by omega)))
    have top : t+n ≤ q.heap.top := Nat.le_trans (Nat.le_succ _) b.2.1
    obtain ⟨a,d,f,_⟩ := blockSlots v.heap (upperBlock (k:=t+n) b (by omega))
    simp [Slots,edits,headSlot v.heap top,a,d,f]

theorem editsShape (v : Valid q) :
    ∃ xs, GSAlloc.reference q.heap = (none,chunk q)::xs ∧ Slots q xs := by
  rcases GSAlloc.outcome v.heap with ⟨_,h⟩|⟨k,pos,t,av,lo,le,_,_,_,_,h⟩
  · refine ⟨[],?_,by simp [Slots]⟩
    rw [chunk,h]; rfl
  have free := v.heap.free _ av.1 av.2.1 _ av.2.2.2
  have chunkSlots' := chunkSlots v.heap free.1
  have hs := headSlot v.heap av.2.1
  have dx : Slots q ((divide t pos (k-t)).flatMap (edits q.heap)) :=
    splitSlots v lo (by rw [Nat.add_sub_of_le le]; exact free.1)
  rw [chunk,h]
  simp only [edits,List.cons_append,List.head?_cons,Option.map_some,Option.getD_some]
  refine ⟨_,rfl,?_⟩
  have init : Slots q (edits q.heap (.init pos)) := by
    simp [Slots,edits,chunkSlots'.1,chunkSlots'.2.1,chunkSlots'.2.2.1]
  have tail := init.append dx
  cases eq : q.heap.next pos with
  | none =>
    intro e he
    simp only [Option.elim_none,List.nil_append,List.mem_cons] at he
    rcases he with rfl|h
    · exact ⟨_,rfl,hs⟩
    exact tail _ (by simpa only [edits,List.cons_append,List.nil_append,List.mem_cons] using h)
  | some y =>
    have sy := (blockSlots v.heap (free.2.2 y eq).1).2.2.1
    intro e he
    simp only [Option.elim_some,List.cons_append,List.nil_append,List.mem_cons] at he
    rcases he with rfl|rfl|h
    · exact ⟨_,rfl,hs⟩
    · exact ⟨_,rfl,sy⟩
    exact tail _ (by simpa only [edits,List.cons_append,List.nil_append,List.mem_cons] using h)

theorem afterAlloc {M : Type} (v : Valid q) (store : M → Word → Word → M)
    (p a : Word) (m : M) (P : M → Prop) (first : P (store m a (chunk q)))
    (kept : ∀ t i, Slot q.heap i → ∀ x, P t → P (store t (p+word i) x)) :
    P (GSAlloc.expected store p a q.heap m) := by
  obtain ⟨xs,eq,slots⟩ := editsShape v
  have rest (l : List GSAlloc.Edit) (h : Slots q l) (n : M) (hn : P n) :
      P (GSAlloc.applyEdits store p a n l) := by
    induction l generalizing n with
    | nil => exact hn
    | cons e es ih =>
      obtain ⟨i,loc,si⟩ := h e (by simp)
      rw [GSAlloc.applyEdits,List.foldl_cons,loc,Option.elim_some]
      exact ih (fun z hz => h z (by simp [hz])) _ (kept n i si _ hn)
  rw [GSAlloc.expected,eq]
  exact rest xs slots _ first

theorem heapInputs {read old : Word → Word} {p a : Word} (v : Valid q) (i : Inputs old p a q)
    (arg : read (a+8) = word (total q))
    (same : ∀ j, Slot q.heap j → read (p+word j) = old (p+word j)) :
    GSAlloc.Inputs read p (a+8) q.heap := by
  refine ⟨by rw [arg,v.bytes],(same _ (GSAlloc.offSlot v.heap)).trans i.start,
    (same _ (GSAlloc.sizeSlot v.heap)).trans i.capacity,(same _ (GSAlloc.usageSlot v.heap)).trans i.used,?_,?_⟩
  · exact fun k l h => (same _ (headSlot v.heap h)).trans (i.first k l h)
  intro k l h pos first
  exact (same _ (blockSlots v.heap (v.heap.free k l h pos first).1).2.1).trans (i.next _ l h _ first)

theorem separateWords {p a : Word} {i j : Nat} (hi : i+8 ≤ 40) (hj : j+8 ≤ 40)
    (apart : i+8 ≤ j ∨ j+8 ≤ i) (h : SeenFind.AtByte (p+word i) 8 a) :
    ¬SeenFind.AtByte (p+word j) 8 a := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := h
  rintro ⟨⟨y,hy⟩,eq⟩
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,GSAlloc.word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega

end Libp2p.GSRpc
