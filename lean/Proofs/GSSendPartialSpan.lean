import Proofs.GSSendPartialWords

namespace Libp2p.GSSendPartial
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

end Libp2p.GSSendPartial
