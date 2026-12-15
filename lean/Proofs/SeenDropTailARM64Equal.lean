import Requirements.SeenDropTailARM64Equal
import Proofs.SeenDropTailARM64Enter
namespace Libp2p.SeenDropTail.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


theorem bound (e : CallBoundary b s q) : (events b s q).length ≤ 5 + 1000 * q.del.slots := by
  by_cases h : q.used = 0
  · simp [events,prologue,h] <;> omega
  have bd := IdxDel.ARM64.traceBound (b+24) (ptr s) (arg s) (input s) 0 (e.inner h).valid
  simp only [events,prologue,if_neg h,List.length_append,List.length_cons,List.length_nil]
  change (IdxDel.ARM64.events (b+24) s q.del).length ≤ _ at bd
  omega

theorem unique (h : Run b s t q) (g : Run b s u q) : t = u :=
by
  unfold Run at h g
  split at h
  · rename_i emp
    rw [if_pos emp] at g
    exact segment_unique h g rfl
  · rename_i nz
    rw [if_neg nz] at g
    obtain ⟨a,first,last⟩ := h
    obtain ⟨b,first',last'⟩ := g
    cases segment_unique first first' rfl
    exact IdxDel.ARM64.segment_unique last last' rfl

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = 0 ∧
      t.mem = result s q ∧ Footprint s t q := by
  by_cases emp : q.used = 0
  · obtain ⟨t,seg,abi,status,mem⟩ := empty e emp
    refine ⟨t,by rw [Run,if_pos emp]; exact seg,abi,status,by rw [mem,result,reference,if_pos emp],?_⟩
    unfold Footprint
    rw [mem]
    simp
  obtain ⟨u,seg,h⟩ := decrement e emp
  have st := stable h
  obtain ⟨t,run,abi,status,mem,foot⟩ := IdxDel.ARM64.verified (enter e emp h)
  refine ⟨t,?_,?_,status,?_,?_⟩

  · rw [Run,if_neg emp]
    refine ⟨u,seg,?_⟩
    obtain ⟨_,_,_,_,idx,key,tab,_⟩ := h
    unfold IdxDel.ARM64.Run IdxDel.ARM64.events at run
    change IdxDel.ARM64.ptr u = IdxDel.ARM64.ptr s at idx
    change IdxDel.ARM64.arg u = IdxDel.ARM64.arg s at key
    change IdxDel.ARM64.input u = IdxDel.ARM64.input s at tab
    rwa [idx,key,tab] at run
  · obtain ⟨_,_,am,_,_,_,_,lr,_,regs⟩ := h
    exact ⟨abi.1.trans lr,abi.2.1.trans am,fun i hi => (abi.2.2 i hi).trans (regs i hi)⟩
  · obtain ⟨_,_,_,_,idx,_,_,_,m,_⟩ := h
    change t.mem = IdxDel.reference q.del Memory.write32 (ptr u) u.mem at mem
    rw [mem,idx,m,result,reference,if_neg emp]
  · obtain ⟨_,_,_,_,idx,_⟩ := h
    refine ⟨fun a => (foot.1 a).trans (st.1 a),?_⟩
    intro a ha
    apply Eq.trans _ (st.2.2.2 a (fun hc => ha (.inl hc)))
    apply foot.2
    change ¬Contains (ptr u) _ a
    rw [idx]
    exact fun hc => ha (.inr hc)

theorem tracePublic : PublicTraceClaim := by
  intro b s t q es et a d h cnt
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [events,prologue,IdxDel.ARM64.events,cnt,a,d,h]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,tracePublic,?_,⟨by decide +kernel,IdxDel.ARM64.equal.timing.1,tracePublic⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · refine ⟨t,run,status,mods,?_⟩
    intro absent
    rw [mods,result,reference,if_pos absent]
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound e,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩



end Libp2p.SeenDropTail.ARM64
