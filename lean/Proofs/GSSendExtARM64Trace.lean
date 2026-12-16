import Requirements.GSSendExtARM64Equal
import Proofs.GSSendExtARM64Send
namespace Libp2p.GSSendExt.ARM64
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

section
open GSRpc.ARM64
theorem GSRpcTrace (b : Word) (q : GSRpc.Request) (same : ptr s = ptr t) (input : arg s = arg t) (stack : s.sp = t.sp) :
    GSRpc.ARM64.events b s q = GSRpc.ARM64.events b t q := by
  have mid : GSRpc.ARM64.middle b s q = GSRpc.ARM64.middle b t q := by
    exact matchesCall same input b q

  simp only [GSRpc.ARM64.events,GSRpc.ARM64.before,GSRpc.ARM64.initial,saveBody,GSRpc.ARM64.reserve,mid,GSRpc.ARM64.afterCall,
    checkChunk,writePhase,prepareWrite,writeKey,keyAt,origin,GSRpc.ARM64.exitPhase,GSRpc.ARM64.frame,same,input,stack]

end

section
open GSPush.ARM64
theorem GSPushTrace (b : Word) (q : GSPush.Request) (same : ptr s = ptr t) (input : arg s = arg t) (stack : s.sp = t.sp) :
    GSPush.ARM64.events b s q = GSPush.ARM64.events b t q := by
  simp only [GSPush.ARM64.events,GSPush.ARM64.before,gates,appendTrace,tagPhase,flagsPhase,peerPhase,sizePhase,chunkPhase,
    attachPhase,releasePhase,GSPush.ARM64.middle,GSPush.ARM64.afterCall,GSPush.ARM64.frame,same,input,stack]

end

theorem traceEq (b : Word) (q : Request) (same : ptr s = ptr t) (input : arg s = arg t) (stack : s.sp = t.sp) :
    events b s q = events b t q := by
  have rpcEq : rpcEvents b s q = rpcEvents b t q := by
    exact GSRpcTrace (s:=nested s) (t:=nested t) _ _ same input
      (show frame s = frame t by rw [frame,frame,stack])
  have pushEq : pushEvents b s q = pushEvents b t q := by
    exact GSPushTrace (s:=nested s) (t:=nested t) _ _ same input
      (show frame s = frame t by rw [frame,frame,stack])
  simp only [events,initial,reservePhase,checkPhase,fillPhase,exitPhase,rpcEq,pushEq,
    frame,same,input,stack]

theorem unique (h : Run b s t q) (g : Run b s u q) : t = u := by
  obtain ⟨x,y,l,m,n⟩ := h
  obtain ⟨x',y',l',m',n'⟩ := g
  cases segment_unique l l' rfl
  suffices y = y' by cases this; exact segment_unique n n' rfl
  unfold Body at m m'
  by_cases flag : q.enabled = 0 <;> simp only [flag,↓reduceIte] at m m'
  · exact m.trans m'.symm
  obtain ⟨v,w,z,first,_,_,_,call,nextStep,rest⟩ := m
  obtain ⟨v',w',z',first',_,_,_,call',nextStep',rest'⟩ := m'
  cases segment_unique first first' rfl
  cases GSRpc.ARM64.unique call call'
  cases segment_unique nextStep nextStep' rfl
  unfold Dispatch at rest rest'
  by_cases skip : place q = 0 <;> simp only [skip,↓reduceIte] at rest rest'
  · exact rest.trans rest'.symm
  obtain ⟨i,a,_,_,_,c⟩ := rest
  obtain ⟨i',a',_,_,_,c'⟩ := rest'
  cases segment_unique a a' rfl
  exact GSPush.ARM64.unique c c'

theorem bound (run : Run b s t q) : (events b s q).length ≤ 4020 := by
  obtain ⟨_,_,_,m,_⟩ := run
  unfold events
  unfold Body at m
  by_cases flag : q.enabled = 0 <;> simp only [flag,↓reduceIte] at m ⊢
  · simp [initial,exitPhase]
  obtain ⟨_,_,_,_,_,entry,eq,_,_,rest⟩ := m
  have first := GSRpc.ARM64.bound entry
  rw [eq] at first
  unfold Dispatch at rest
  by_cases skip : place q = 0 <;> simp only [skip,↓reduceIte] at rest ⊢
  · simp only [initial,reservePhase,checkPhase,exitPhase,List.length_append,List.length_cons,List.length_nil]
    omega
  obtain ⟨_,_,_,_,same,call⟩ := rest
  have last := GSPush.ARM64.bound call
  rw [same] at last
  simp only [initial,reservePhase,checkPhase,fillPhase,exitPhase,List.length_append,List.length_cons,List.length_nil]
  omega

end Libp2p.GSSendExt.ARM64
