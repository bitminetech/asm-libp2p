import Proofs.GSSendMsgWords

namespace Libp2p.GSSendMsg
open GSRpc (code)
variable {p x : Word} {q : Request}

def Target (p : Word) (q : Request) (x : Word) :=
  ∃ i < (payload q).length, x = address p q + word i

theorem lower (v : Valid q) (nz : place q ≠ 0) : q.heap.start ≤ (place q).toNat := by
  rcases (GSRpc.outcome v.reserve).2.2 with h|⟨ne,atPlace,_⟩
  · exact (nz h.2.1).elim
  rcases GSAlloc.outcome v.reserve.heap with ⟨_,fail⟩|⟨k,pos,target,av,_,_,_,_,_,_,ok⟩
  · exact (ne (by rw [GSRpc.chunk,fail]; rfl)).elim
  have first : GSRpc.chunk (rpc q) = word (GSAlloc.payload q.heap pos) := by rw [GSRpc.chunk,ok]; rfl
  have cap : pos + 2^k ≤ q.heap.capacity :=
    (v.reserve.heap.free k av.1 av.2.1 pos av.2.2.2).1.2.2.2
  have bound : q.heap.start + q.heap.capacity < 2^64 := v.reserve.heap.extent
  have fits := av.2.2.1
  unfold GSAlloc.fits at fits
  change _ ≤ (GSRpc.place (rpc q)).toNat
  rw [atPlace,first,GSAlloc.exactWord (by unfold GSAlloc.payload; omega)]
  unfold GSAlloc.payload
  omega

theorem untouched (v : Valid q) (nz : place q ≠ 0) {i : Nat} (hi : i < 456) :
    ¬Target p q (topicSlot p q + word i) := by
  rintro ⟨j,hj,eq⟩
  have low := lower v nz
  have high := span v nz
  have top : q.heap.extent < 2^64 := v.reserve.heap.extent
  have off := v.topic.2.1
  simp only [topicSlot,address,BitVec.add_assoc,BitVec.add_right_inj] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_add,word,GSRpc.word,GSAlloc.word,BitVec.toNat_ofNat] at z
  omega

theorem untouchedLen (v : Valid q) (nz : place q ≠ 0)
    (h : SeenFind.AtByte (topicSlot p q+16) 8 x) : ¬Target p q x := by
  obtain ⟨⟨j,hj⟩,rfl⟩ := h
  simpa [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc] using
    untouched (p:=p) v nz (i:=16+j) (by omega)

theorem untouchedName (v : Valid q) (nz : place q ≠ 0) {i : Nat} (h : i < q.name.length) :
    ¬Target p q (source p q + word i) := by
  have := v.limit
  simpa [source,word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc] using
    untouched (p:=p) v nz (i:=32 + i) (by omega)

theorem untouchedData (v : Valid q) (nz : place q ≠ 0) {i : Nat} (hi : i < q.content.length) :
    ¬Target p q (dataPtr p q + word i) := by
  rintro ⟨j,hj,eq⟩
  have high := span v nz
  have top : q.heap.extent < 2^64 := v.reserve.heap.extent
  have off := v.sourceSpan
  have sep := v.disjoint nz
  simp only [dataPtr,address,BitVec.add_assoc,BitVec.add_right_inj] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_add,word,GSRpc.word,GSAlloc.word,BitVec.toNat_ofNat] at z
  omega

def Offsets (p : Word) (q : Request) (x : Word) (n : Nat) :=
  ∀ i < n, Target p q (x + word i)

theorem Offsets.head {n : Nat} (h : Offsets p q x (n+1)) : Target p q x := by
  simpa [word,GSRpc.word,GSAlloc.word] using h 0 (by omega)
theorem Offsets.rest {n : Nat} (h : Offsets p q x (n+1)) : Offsets p q (x+1) n := by
  intro i hi
  simpa [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc] using h (1 + i) (by omega)
theorem Offsets.split {n m : Nat} (h : Offsets p q x (n+m)) :
    Offsets p q x n ∧ Offsets p q (x+word n) m := by
  refine ⟨fun i hi => h i (by omega),?_⟩
  intro i hi
  simpa [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc] using h (n + i) (by omega)

theorem ranges (p : Word) (q : Request) :
    let a := address p q
    let d := a+1+word (code (inner q)).length
    let k := d+word q.content.length
    Target p q a ∧ Offsets p q (a+1) (code (inner q)).length ∧ Offsets p q d q.content.length ∧ Target p q k ∧
    Offsets p q (k+1) (code (count q)).length ∧
    Offsets p q (k+1+word (code (count q)).length) q.name.length := by
  have h : Offsets p q (address p q) (payload q).length := fun i hi => ⟨i,hi,rfl⟩
  rw [wire] at h
  simp only [List.length_cons,List.length_append] at h
  have z := h.rest.split.2.split
  exact ⟨h.head,h.rest.split.1,z.1,z.2.head,z.2.rest.split.1,z.2.rest.split.2⟩

end Libp2p.GSSendMsg
