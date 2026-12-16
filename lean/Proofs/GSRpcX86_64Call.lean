import Proofs.GSRpcX86_64Before
namespace Libp2p.GSRpc.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem target (a : Args b s t q) : ret t = b+66 := by
  unfold ret
  rw [a.stack,a.memory,saved,write]
  exact readStored _ _ _


theorem boundary (e : Boundary r b s q) (a : Args b s t q) :
    GSAlloc.X86_64.Boundary r (b-2368) t q.heap := by
  have st : Stable (owned s q) s.mem t.mem := by
    rw [a.memory]
    exact widen (preparedOk b s q) fun _ h => h.imp_right Or.inr
  have state : GSAlloc.X86_64.ptr t = s.regs.rdi := a.state
  have outEq : GSAlloc.X86_64.out t = s.regs.rsi := a.request
  have input : GSAlloc.X86_64.arg t = s.regs.rsi+8 := congrArg (· + 8) outEq
  have span := e.requestSpan
  have align := e.requestAlignment
  have covers : ∀ x, GSAlloc.X86_64.owned t q.heap x → stateBytes s q x ∨ requestBytes s x := by
    rintro x (hx | ⟨i,si,hx⟩)
    · rw [outEq] at hx
      exact .inr (baseRange (asRegion.mpr hx))
    · rw [state] at hx
      exact .inl (heapRange si (asRegion.mpr hx))

  have lo := e.lower
  have hi := e.upper
  change b.toNat + 202 ≤ 2^64 at hi
  have sp := e.space
  have al := e.alignedStack
  have next : GSAlloc.X86_64.ret t = b+66 := target a
  refine ⟨e.valid.heap,?_,a.pc,a.live,e.leafCode,by bv_omega,e.leaf25,e.leaf62,e.leaf65,e.leaf99,
    e.leaf149,e.leaf173,e.leaf237,e.leaf260,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold GSAlloc.X86_64.ImageLoaded
    rw [←e.callee]
    apply List.map_congr_left
    intro i h
    apply congrArg UInt8.ofBitVec
    exact st _ (fun h' => (e.separate _ h').2.1 ⟨i,List.mem_range.mp h,rfl⟩)

  · rw [state,input,a.memory]
    exact heapInput e
  · rw [state]; exact e.stateSpan
  · rw [input]; bv_omega
  · rw [outEq]; omega
  · rw [state,input,outEq]
    exact ⟨e.stateAlignment,by bv_omega,align⟩
  · intro x hx hx'
    rw [input] at hx
    rcases hx' with hout | ⟨i,si,hs⟩
    · rw [outEq] at hout
      apply separateWords (i:=8) (j:=0) (by decide) (by decide) (by decide) (asRegion.mpr hx)
      simpa [word,GSAlloc.word] using (asRegion.mpr hout)
    · rw [state] at hs
      exact e.unaliased _ (.inr (heapRange si (asRegion.mpr hs))) (requestRange (j:=8) (by decide) (asRegion.mpr hx))
  · intro i si x hx hx'
    rw [state] at hx
    rw [outEq] at hx'
    exact e.unaliased _ (.inr (heapRange si (asRegion.mpr hx))) (baseRange (asRegion.mpr hx'))

  · rw [input]; exact (e.request 8 (by decide) (by decide)).1
  · rw [outEq]; simpa [word,GSAlloc.word] using (e.request 0 (by decide) (by decide)).2
  · rw [state]; exact e.grants
  · rw [a.stack]; unfold frame; bv_omega
  · rw [a.stack]; unfold frame; bv_omega
  · intro x hx
    have c := covers _ hx
    have sep := e.separate _ (.inr c)
    rw [a.stack,next]
    refine ⟨sep.2.1,fun h => ?_,fun h =>
      sep.1 (asRegion.mp (subrange 66 (by decide +kernel) (asRegion.mpr h)))⟩
    have z := stackBase (s:=s) (asRegion.mpr h)
    exact c.elim (fun v => e.disjoint _ v z) (e.unaliased _ (.inl z))
  · rw [a.stack]; exact (e.stack _ (.inl rfl)).1
  · rw [next]; exact e.canonicalNext
  · intro off hoff
    rw [next]
    have le : ∀ i ∈ GSAlloc.X86_64.offsets, i < 270 := by decide +kernel
    have lim := le off hoff
    bv_omega

end Libp2p.GSRpc.X86_64
