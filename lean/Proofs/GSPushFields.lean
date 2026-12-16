import Requirements.GSPush

namespace Libp2p.GSPush
variable {q : Request}

def Cell (p : Word) (q : Request) (a : Word) : Prop :=
  ∃ i, HeapFree.Slot q.heap i ∧ a = p + word i

theorem peerCell (v : Valid q) (p : Word) (k : Nat) (al : k % 8 = 0) (hi : k+8 ≤ 184) :
    Cell p q (record p q + word k) := by
  have := v.aligned
  have := v.upper
  refine ⟨q.peer+k,⟨by omega,by unfold HeapFree.Request.extent; omega⟩,?_⟩
  simp only [record,word,HeapFree.word,BitVec.ofNat_add,BitVec.add_assoc]

theorem headerCell (v : Valid q) (p : Word) (k : Nat) (al : k % 8 = 0) (hi : k+8 ≤ 2008) :
    Cell p q (p + word k) := by
  have := v.lower
  have := v.upper
  exact ⟨k,⟨al,by unfold HeapFree.Request.extent; omega⟩,rfl⟩

theorem streamCell (v : Valid q) (r : ready q) (p : Word) (k : Nat) (al : k % 8 = 0)
    (hi : k+8 ≤ 368) : Cell p q (stream p q + word k) := by
  obtain ⟨_,align,high⟩ := v.table r
  have := v.upper
  have sl : slot q % 8 = 0 := by unfold slot StreamAt.slotOffset StreamAt.streamStride; omega
  refine ⟨slot q+k,⟨by omega,by unfold HeapFree.Request.extent; omega⟩,?_⟩
  simp only [stream,word,HeapFree.word,BitVec.ofNat_add,BitVec.add_assoc]

theorem chunkCell (v : Valid q) (p : Word) : Cell p q (chunk p q+8) := by
  obtain ⟨b,eq,hb⟩ := v.allocation
  have valid := (v.heap.allocated b eq).1
  have := valid.2.2.2.1
  have := valid.2.2.2.2.1
  have := v.heap.aligned
  refine ⟨q.heap.start+b.pos+16+8,⟨by omega,by unfold HeapFree.Request.extent; omega⟩,?_⟩
  simp [chunk,HeapFree.Request.offset,eq,word,HeapFree.word,BitVec.ofNat_add,BitVec.add_assoc]

theorem linkCell (v : Valid q) (a : accept q) (p : Word) : Cell p q (link p q) := by
  unfold link
  split
  · exact streamCell v a.1 p 88 (by decide) (by decide)
  · next ne =>
    refine ⟨_,(v.previous a ne).2.1,?_⟩
    simp [word,HeapFree.word]

theorem slotAddr (q : Request) : word q.table + q.outbound * 368 = word (slot q) := by
  unfold slot StreamAt.slotOffset StreamAt.streamStride word HeapFree.word
  rw [BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rfl

end Libp2p.GSPush
