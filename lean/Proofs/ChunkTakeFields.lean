import Requirements.ChunkTake
import Proofs.SeenFindTransport

namespace Libp2p.ChunkTake
variable {q : Request}

def Cell (p : Word) (q : Request) (a : Word) : Prop :=
  ∃ i, HeapFree.Slot q.heap i ∧ a = p + word i

theorem streamCell (v : Valid q) (p : Word) (k : Nat) (al : k % 8 = 0)
    (hi : k+8 ≤ 368) : Cell p q (stream p q + word k) := by
  have := v.aligned
  have := v.upper
  refine ⟨q.slot+k,⟨by omega,by unfold HeapFree.Request.extent; omega⟩,?_⟩
  simp only [stream,word,HeapFree.word,BitVec.ofNat_add,BitVec.add_assoc]

theorem chunkCell (v : Valid q) (p : Word) (k : Nat) (al : k % 8 = 0) (hi : k+8 ≤ 24) :
    Cell p q (chunk p q+word k) := by
  obtain ⟨b,eq,hb⟩ := v.allocation
  have valid := (v.heap.allocated b eq).1
  have := valid.2.2.2.1
  have := valid.2.2.2.2.1
  have := v.heap.aligned
  refine ⟨q.heap.start+b.pos+16+k,⟨by omega,by unfold HeapFree.Request.extent; omega⟩,?_⟩
  simp [chunk,HeapFree.Request.offset,eq,word,HeapFree.word,BitVec.ofNat_add,BitVec.add_assoc]

theorem exactCount (v : Valid q) : Outcome q := by
  have := v.unsent
  have := v.queued
  unfold Outcome complete count remaining
  split <;> bv_omega


open SeenFind (AtByte)

def Edited (p : Word) (q : Request) (a : Word) :=
  AtByte (chunk p q+16) 8 a ∨ AtByte (stream p q+104) 8 a ∨
  AtByte (stream p q+88) 8 a ∨ AtByte (stream p q+96) 8 a

theorem offsetFacts (v : Valid q) :
    q.heap.start+16 ≤ q.heap.offset.toNat ∧ q.heap.offset.toNat+24 ≤ q.heap.extent ∧
    q.heap.offset.toNat % 8 = 0 := by
  obtain ⟨b,eq,hb⟩ := v.allocation
  have valid := (v.heap.allocated b eq).1
  have := valid.2.2.2.1
  have := valid.2.2.2.2.1
  have := v.heap.aligned
  have := v.heap.extent
  unfold HeapFree.Request.extent at *
  simp only [HeapFree.Request.offset, eq, Option.elim_some, HeapFree.word, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show q.heap.start+b.pos+16 < 2^64 by omega)]
  omega

theorem editedSlot (v : Valid q) {p a : Word} (h : Edited p q a) :
    ∃ i, HeapFree.Slot q.heap i ∧ AtByte (p+word i) 8 a ∧
    (i = q.heap.offset.toNat+16 ∨ 2008 ≤ i ∧ i+8 ≤ q.heap.start) := by
  obtain ⟨lo,hi,al⟩ := offsetFacts v
  have low := v.lower
  have high := v.upper
  have align := v.aligned
  rcases h with h|h|h|h
  · refine ⟨q.heap.offset.toNat+16,⟨by omega, by omega⟩,?_,.inl rfl⟩
    simpa [chunk, word, HeapFree.word, BitVec.ofNat_add, BitVec.add_assoc] using h
  · refine ⟨q.slot+104,⟨by omega, by omega⟩,?_,.inr ⟨by omega, by omega⟩⟩
    simpa [stream, word, HeapFree.word, BitVec.ofNat_add, BitVec.add_assoc] using h
  · refine ⟨q.slot+88,⟨by omega, by omega⟩,?_,.inr ⟨by omega, by omega⟩⟩
    simpa [stream, word, HeapFree.word, BitVec.ofNat_add, BitVec.add_assoc] using h
  · refine ⟨q.slot+96,⟨by omega, by omega⟩,?_,.inr ⟨by omega, by omega⟩⟩
    simpa [stream, word, HeapFree.word, BitVec.ofNat_add, BitVec.add_assoc] using h

theorem protectedSlot (v : Valid q) {p a : Word} {j : Nat} (sj : HeapFree.Slot q.heap j)
    (lo : j < 2008 ∨ q.heap.start ≤ j) (ne : j ≠ q.heap.offset.toNat + 16)
    (here : AtByte (p+word j) 8 a) : ¬Edited p q a := by
  intro h
  obtain ⟨i,si,⟨u,rfl⟩,pos⟩ := editedSlot v h
  obtain ⟨w,eq⟩ := here
  have := v.heap.extent
  obtain ⟨ai,hi⟩ := si
  obtain ⟨aj,hj⟩ := sj
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_right_inj] at eq
  have he := congrArg BitVec.toNat eq
  change (word i+word u.val).toNat = (word j+word w.val).toNat at he
  unfold word HeapFree.word at he
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show i+u.val < 2^64 by omega), Nat.mod_eq_of_lt (show j+w.val < 2^64 by omega)] at he
  omega

theorem nextProtected (v : Valid q) {p a : Word} (here : AtByte (chunk p q) 8 a) :
    ¬Edited p q a := by
  obtain ⟨lo,hi,al⟩ := offsetFacts v
  apply protectedSlot v (j := q.heap.offset.toNat) ⟨al,by omega⟩ (.inr (by omega)) (by omega)
  simpa [chunk,word,HeapFree.word] using here

end Libp2p.ChunkTake
