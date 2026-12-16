import Proofs.ChunkTakeX86_64Setup

namespace Libp2p.ChunkTake.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem target (a : Args b s t q) : ret t = b+137 := by
  unfold ret
  rw [a.stack,a.memory,saved,write]
  exact readStored _ _ _

theorem boundary (e : Boundary r b s q) (a : Args b s t q) :
    HeapFree.X86_64.Boundary r (b-42752) t q.heap := by
  have lo := e.lower
  have hi := e.upper
  change b.toNat + 142 ≤ 2^64 at hi
  have sp := e.space
  have al := e.alignedStack
  have next : HeapFree.X86_64.ret t = b+137 := target a
  refine ⟨e.valid.heap,?_,a.pc,a.live,e.leafCode,e.c77,e.c127,e.c130,e.c141,e.c161,e.c195,e.c198,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold HeapFree.X86_64.ImageLoaded
    rw [a.memory,←e.callee]
    apply List.map_congr_left
    intro i hi
    apply congrArg UInt8.ofBitVec
    exact savedOk b s q _ (fun h => (e.separate _ (within e _ h)).2.1 ⟨i,List.mem_range.mp hi,rfl⟩)
  · change (b-42752).toNat + 204 ≤ 2^64
    bv_omega
  · rw [a.state,a.request,a.memory]
    exact heapInput e
  · rw [a.request]; exact e.input
  · rw [a.state]; exact e.grants
  · rw [a.request]; have := e.requestSpan; omega
  · rw [a.request]; exact e.requestAlignment
  · rw [a.state]; exact e.stateSpan
  · rw [a.state]; exact e.stateAlignment
  · rw [a.stack]; unfold frame; bv_omega
  · rw [a.stack]; unfold frame; bv_omega
  · rintro x ⟨i,si,h⟩
    rw [a.state] at h
    have state := wordInside si h
    have sep := e.separate _ (.inr (.inl state))
    rw [a.request,a.stack,next]
    refine ⟨sep.2.1,sep.2.2.1,fun v => e.disjoint _ state (low v),?_⟩
    exact fun v => sep.1 (asRegion.mp (subrange 137 (by decide +kernel) (asRegion.mpr v)))
  · rw [a.stack]; exact (e.stack _ (.inl rfl)).1
  · rw [next]; exact e.canonicalNext
  · intro off hoff
    rw [next]
    have le : ∀ i ∈ HeapFree.X86_64.offsets, i < 204 := by decide +kernel
    have lim := le off hoff
    bv_omega

theorem keptTrans (a : Kept s t) (z : HeapFree.X86_64.Kept t u) : Kept s u := by
  unfold Kept at a ⊢
  unfold HeapFree.X86_64.Kept at z
  simp_all


theorem finishHeap (e : Boundary r b s q) (reject : complete q) (a : Args b s u q) (abi : HeapFree.X86_64.Preserved u t)
    (zero : t.regs.rax = 0#64) (mem : t.mem = HeapFree.X86_64.result u q.heap)
    (foot : HeapFree.X86_64.Footprint u t q.heap) : Done b s t q := by
  refine ⟨abi.2.1.trans (target a),abi.2.2.2,?_,keptTrans a.regs abi.1,?_,zero,?_⟩
  · rw [result,reference,if_pos reject,mem,HeapFree.X86_64.result,a.state,a.memory]
    rfl
  · rw [abi.2.2.1,a.stack,slotEq]
  intro x hx
  refine (foot x ?_).trans ?_
  · rintro ⟨i,si,h⟩
    rw [a.state] at h
    exact hx (.inr (.inl (wordInside si h)))
  rw [a.memory]
  exact savedOk b s q _ (fun h => hx (within e _ h))

end Libp2p.ChunkTake.X86_64
