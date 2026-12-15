import Proofs.QFinNotifyARM64Equal
import Requirements.QFinARM64Equal
import Proofs.QFinARM64Outside
import Proofs.QFinARM64Unmapped
import Proofs.QFinARM64Dead
import Proofs.QFinARM64Stale
import Proofs.QFinARM64Found
namespace Libp2p.QFin.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem newPtr (s : State) (q : Request) :
    QFinNotify.ARM64.ptr (s.writeReg64 .x0 (record (ptr s) q)) = record (ptr s) q := rfl

theorem newArg (s : State) (q : Request) :
    QFinNotify.ARM64.arg (s.writeReg64 .x0 (record (ptr s) q)) = arg s := rfl

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = status q ∧
      t.mem = result s q ∧ Footprint s t q := by
  by_cases h : hit q
  · obtain ⟨hi,hm,hl,hs⟩ := h
    have selected : hit q := ⟨hi,hm,hl,hs⟩
    obtain ⟨v,first,ready⟩ := found e hi hm hl hs
    obtain ⟨t,run,abi,st,mem,safe⟩ := QFinNotify.ARM64.verified (e.notify selected v ready)
    obtain ⟨mv,_,_,sp,p,d,_,env,kept⟩ := ready
    have tr : body b s q = QFinNotify.ARM64.events (b+96) v (fin q) := by
      simp [body,QFinNotify.ARM64.events,newPtr,newArg,QFinNotify.ARM64.ptr,QFinNotify.ARM64.arg,ptr,arg,p,d,sp]
    refine ⟨t,⟨v,first,?_⟩,?_,?_,?_,?_⟩
    · rw [if_pos selected,tr]
      exact run
    · exact ⟨abi.1.trans (kept 30 (by decide)),abi.2.1.trans env,
        fun i lo => (abi.2.2 i lo).trans (kept i lo)⟩
    · rw [status,selection,if_pos selected,if_neg (nonzero selected)]
      exact st
    · rw [result,reference,selection,if_pos selected,if_neg (nonzero selected),← recordEq]
      simpa only [QFinNotify.ARM64.result,QFinNotify.ARM64.ptr,QFinNotify.ARM64.arg,ptr,arg,p,d,mv] using mem
    · simpa only [Footprint,owned,selected,true_and,QFinNotify.ARM64.Footprint,QFinNotify.ARM64.owned,QFinNotify.ARM64.ptr,QFinNotify.ARM64.arg,ptr,arg,p,d,mv] using safe
  have miss : ∃ u, Segment b s (visits b s q) u ∧ Preserved s u ∧ ptr u = 0 ∧ u.mem = s.mem := by
    by_cases hi : hasKey q
    · by_cases hm : mapped q
      · by_cases hl : live q
        · exact stale e hi hm hl (fun hs => h ⟨hi,hm,hl,hs⟩)
        exact dead e hi hm hl
      exact unmapped e hi hm
    exact outside e hi
  obtain ⟨u,step,abi,st,mem⟩ := miss
  refine ⟨u,⟨u,step,by rw [if_neg h]⟩,abi,?_,?_,?_⟩
  · simpa [status,selection,h] using st
  · simpa [result,reference,selection,h] using mem
  · simp [Footprint,mem]

theorem unique (x : Run b s t q) (y : Run b s u q) : t = u := by
  obtain ⟨v,x,hx⟩ := x
  obtain ⟨w,y,hy⟩ := y
  have same := segment_unique x y rfl
  subst w
  by_cases h : hit q
  · rw [if_pos h] at hx hy
    exact QFinNotify.ARM64.segment_unique hx hy rfl
  rw [if_neg h] at hx hy
  exact hx.trans hy.symm

theorem bound (b : Word) (s : State) (q : Request) : (events b s q).length ≤ 60 := by
  have pre : (visits b s q).length ≤ 22 := by
    unfold visits route
    repeat' split
    all_goals simp
  have post : (body b s q).length ≤ 34 := QFinNotify.ARM64.bound _ _ _
  rw [events,List.length_append]
  split
  · omega
  simp; omega

theorem publicTrace : PublicTraceClaim := by
  intro b s t q es et a d h
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp [events,visits,body,QFinNotify.ARM64.events,newPtr,newArg,a,d,h]⟩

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
  · exact ⟨t,run,status,mods,outcome q⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound b s q,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩

end Libp2p.QFin.ARM64
