import Proofs.GSRpcARM64Before
namespace Libp2p.GSRpc.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)

theorem boundary (e : CallBoundary b s q) (a : Args b s t q) :
    GSAlloc.ARM64.CallBoundary (b-1744) t q.heap := by
  have st : Stable (owned s q) s.mem t.mem := by
    rw [a.memory]
    exact widen (preparedOk s q) fun _ h => h.imp_right Or.inr
  have state : GSAlloc.ARM64.ptr t = (ptr s) := a.state
  have outEq : GSAlloc.ARM64.out t = (arg s) := a.request
  have input : GSAlloc.ARM64.arg t = (arg s)+8 := congrArg (· + 8) outEq
  have span := e.requestSpan
  have align := e.requestAlignment
  have covers : ∀ x, GSAlloc.ARM64.owned t q.heap x → stateBytes s q x ∨ requestBytes s x := by
    rintro x (hx | ⟨i,si,hx⟩)
    · rw [outEq] at hx
      exact .inr (baseRange (hx))
    · rw [state] at hx
      exact .inl (heapRange si (hx))

  have base := e.codeStart
  have upper := e.codeExtent
  have im := loaded e st ⟨16,by decide⟩
  change (b+64).toNat % 4 = 0 ∧ t.mem.canExec (b+64) 4 = true ∧ _ at im
  refine ⟨GSAlloc.ARM64.image_transport e.callee (fun j => st.2.2.2 _ fun h =>
    (e.separate _ h).2.1 ⟨j,rfl⟩),by bv_omega,a.pc,a.live,e.valid.heap,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [a.stack]; exact (alignment e).1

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
      apply separateWords (i:=8) (j:=0) (by decide) (by decide) (by decide) (hx)
      simpa [word,GSAlloc.word] using (hout)
    · rw [state] at hs
      exact e.unaliased _ (.inr (heapRange si (hs))) (requestRange (j:=8) (by decide) (hx))
  · intro i si x hx hx'
    rw [state] at hx
    rw [outEq] at hx'
    exact e.unaliased _ (.inr (heapRange si (hx))) (baseRange (hx'))

  · rw [input]; exact st.2.1 _ _ (e.request 8 (by decide) (by decide)).1
  · rw [outEq]
    apply Eq.trans (st.2.2.1 _ _)
    simpa [word,GSAlloc.word] using (e.request 0 (by decide) (by decide)).2
  · intro i hi
    rw [state]
    exact ⟨st.2.1 _ _ (e.rights _ hi).1,(st.2.2.1 _ _).trans (e.rights _ hi).2⟩
  · intro x hx
    have sep := e.separate _ (.inr (covers _ hx))
    rw [a.link]
    exact ⟨sep.2.1, fun v => sep.1 (subrange 64 (by decide) v)⟩
  · intro i
    rw [a.link]
    have h : (GSAlloc.word (4 * i.val)).toNat < 268 := by
      rw [GSAlloc.exactWord (by omega)]; omega
    bv_omega
  · rw [a.link]; exact im.2.1
  · rw [a.link]; exact im.1

end Libp2p.GSRpc.ARM64
