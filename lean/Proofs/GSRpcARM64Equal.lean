import Requirements.GSRpcARM64Equal
import Proofs.GSRpcLimits
import Proofs.GSRpcARM64Restore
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

theorem unique (h : Run b s t q) (g : Run b s u q) : t = u := by
  obtain ⟨x,y,l,_,_,_,_,c,n⟩ := h
  obtain ⟨x',y',l',_,_,_,_,c',n'⟩ := g
  cases segment_unique l l' rfl
  cases GSAlloc.ARM64.segment_unique c c' rfl
  exact segment_unique n n' rfl

theorem bound (e : CallBoundary b s q) : (events b s q).length ≤ 3000 := by
  have callee : (middle b s q).length ≤ 2600 := GSAlloc.ARM64.bound e.valid.heap
  have a := stepsBound (innerRound b) (by simp [innerRound]) (code q.length).length
  have d := stepsBound (outerRound b) (by simp [outerRound]) (code (body q)).length
  have h := writesBound (outerMore b) (outerLast b) (by intro; simp [outerMore])
    (by intro; simp [outerLast]) (origin s q) (code (body q)).length
  have j := writesBound (innerMore b) (innerLast b) (by intro; simp [innerMore])
    (by intro; simp [innerLast]) (keyAt s q+1) (code q.length).length
  have len := codeLimit q.length
  have len' := codeLimit (body q)
  unfold events before afterCall
  split <;> simp only [writePhase,prepareWrite,writeKey,finishBytes,initial,saveBody,reserve,
    checkChunk,exitPhase,List.length_append,List.length_cons,List.length_nil] <;> omega

theorem matchesCall {t : State} (pt : ptr t = (ptr s)) (ar : arg t = (arg s))
    (b : Word) (q : Request) :
    GSAlloc.ARM64.events (b-1744) t q.heap = middle b s q := by
  unfold middle GSAlloc.ARM64.events
  have same : GSAlloc.ARM64.record (b-1744) t q.heap =
      GSAlloc.ARM64.record (b-1744) s q.heap := by
    funext x
    cases x <;> simp only [GSAlloc.ARM64.record,GSAlloc.ARM64.arg,show GSAlloc.ARM64.ptr t = GSAlloc.ARM64.ptr s from pt,show GSAlloc.ARM64.out t = GSAlloc.ARM64.out s from ar]
  rw [same]


theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = 0 ∧ t.mem = result s q ∧
      Footprint s t q ∧ (∀ t, ptr t = ptr s → arg t = arg s → GSAlloc.ARM64.Safe t q.heap (middle b s q)) := by
  obtain ⟨u,pre,h⟩ := beforeRun e
  obtain ⟨v,call,ret⟩ := invest e h
  obtain ⟨w,phase,ready⟩ := choose e ret
  obtain ⟨z,ep,kept,status,mods⟩ := finish e ready
  refine ⟨z,⟨u,v,pre,boundary e h,h.state,h.request,h.link,call,phase.append ep⟩,
    kept,status,mods,?_,?_⟩
  · unfold Footprint
    rw [mods]
    exact ⟨(finalOk e).1,(finalOk e).2.2.2⟩
  intro t pt ar
  rw [←matchesCall pt ar b q]
  exact GSAlloc.ARM64.safe e.valid.heap

theorem publicTrace : PublicTraceClaim := by
  intro b s t q es et same input stack
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  have mid : middle b s q = middle b t q := by
    exact matchesCall same input b q

  exact ⟨_,_,left,right,by simp only [events,before,initial,saveBody,reserve,mid,afterCall,
    checkChunk,writePhase,prepareWrite,writeKey,keyAt,origin,exitPhase,frame,same,input,stack]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · exact ⟨t,run,status,mods,outcome e.valid⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound e,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩


end Libp2p.GSRpc.ARM64
