import Requirements.PruneToARM64Equal
import Proofs.PruneToARM64Begin
import Proofs.PruneToARM64Called
import Proofs.PruneToARM64Restore
import Proofs.PruneToReference
namespace Libp2p.PruneTo.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)

theorem unique (h : Run b s t q) (g : Run b s u q) : t = u := by
  obtain ⟨u1,v1,x,y,l,round1,_,j,run,_,r⟩ := h
  obtain ⟨u2,v2,x',y',l',round2,_,j',run',_,r'⟩ := g
  cases segment_unique l l' rfl
  cases BackoffSecs.ARM64.PruneCall.unique round1 round2
  cases segment_unique j j' rfl
  cases GSSendPrune.ARM64.unique run run'
  exact segment_unique r r' rfl

theorem bound (v : Valid q) (run : Run b s t q) : (events b s q).length ≤ 7050 := by
  obtain ⟨_,_,_,_,_,_,_,_,mid,eq,_⟩ := run
  have h := GSSendPrune.ARM64.bound v.prune mid
  rw [eq] at h
  have conv : (conversion b s).length = 15 := by simp [conversion]
  simp only [events,List.length_append,initial,epilogue,middle,List.length_map,conv,List.length_cons,List.length_nil]
  omega

theorem traceEq (b : Word) (q : Request) (p : ptr s = ptr t) (a : arg s = arg t)
    (sp : s.sp = t.sp) : events b s q = events b t q := by
  have mid := GSSendPrune.ARM64.traceEq (s:=nested s) (t:=nested t) (b-6832) q.prune p
    (show frame s+32 = frame t+32 by rw [frame,frame,sp])
    (show frame s = frame t by rw [frame,frame,sp])
  simp only [events,mid,initial,epilogue,middle,conversion,frame,p,a,sp]

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = 0 ∧ t.mem = result b s q ∧ Footprint s t q := by
  obtain ⟨v,first,h,lk,p,a⟩ := beginHeader e
  obtain ⟨w,round,ce,post⟩ := roundCall e h lk p a
  obtain ⟨x,next,h,lk,p,a⟩ := prepareSend e post
  obtain ⟨y,mid,eq,c,zero,d⟩ := invoke e h lk p a
  obtain ⟨t,last,abi,status,mem⟩ := finish e c zero d
  refine ⟨t,⟨v,w,x,y,first,round,ce,next,mid,eq,last⟩,abi,status,mem,?_⟩
  unfold Footprint
  rw [mem]
  exact ⟨(full d).1,(full d).2.2.2⟩

theorem publicTrace : PublicTraceClaim := by
  intro b s t q es et same input stack
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,traceEq b q same input stack⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    refine ⟨?_,BackoffSecs.ARM64.equal,GSSendPrune.ARM64.equal⟩
    intro b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,
    ⟨by decide +kernel,BackoffSecs.ARM64.equal.timing,GSSendPrune.ARM64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · exact ⟨t,run,status,mods,outcome e.valid⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound e.valid run,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩


end Libp2p.PruneTo.ARM64
