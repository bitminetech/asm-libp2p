import Proofs.McDropTailARM64Middle
namespace Libp2p.IdxDel.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


theorem withStability (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = 0 ∧
      t.mem = result s q ∧ Stable (owned s q) s.mem t.mem := by
  obtain ⟨v,first,iv,mv⟩ := start e
  obtain ⟨w,y,hashed,iw,mw⟩ := hashEntry e (by simp) iv
    (by rw [mv]; exact initial s q) e.data.2.2.2.1
  obtain ⟨a,homeRun,ia,ma⟩ := foundHome e iw (by rw [mw,mv]; exact initial s q)
  rw [mw,mv] at ma
  rw [← pos_zero e.valid] at ia
  obtain ⟨d,h,j,loop,id',st,md⟩ := eraseLoop e (xs:=q.entries) ia
    (by rw [ma]; exact Intact.start s q) (by simp)
    (fun _ hx => List.mem_cons_of_mem _ hx) e.data.2.2.2.2
  obtain ⟨u,last,abi,value,mu⟩ := finish e id' st
  refine ⟨u,(((first.append hashed).append homeRun).append loop).append last,abi,value,?_,?_⟩
  · rw [mu,md,ma]
    rfl
  · rw [mu]
    exact st

end Libp2p.IdxDel.ARM64

namespace Libp2p.McDropTail.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


theorem delete (e : CallBoundary b s q) (nz : q.used ≠ 0) (h : ToDel b s t q) :
    ∃ u, IdxDel.ARM64.Segment (b-1776) t (delTrace b s q) u ∧ Resume b s u q := by
  obtain ⟨u,run,abi,status,mem,foot⟩ := IdxDel.ARM64.withStability (delEntry e nz h)
  obtain ⟨fix,_,idx,key,tab,lr,m⟩ := h
  change IdxDel.ARM64.ptr t = _ at idx
  change IdxDel.ARM64.arg t = _ at key
  change IdxDel.ARM64.input t = _ at tab
  unfold IdxDel.ARM64.Run IdxDel.ARM64.events at run
  rw [idx,key,tab] at run
  refine ⟨_,run,fix.next abi,abi.1.trans lr,status,?_,?_,?_⟩
  · rw [mem,IdxDel.ARM64.result,idx,m,result,reference,if_neg nz]
    rfl
  · have st := widenPrior (pushed s b q)
    rw [← m] at st
    refine ⟨fun a => (foot.1 a).trans (st.1 a),
      fun a n ha => foot.2.1 _ _ (st.2.1 _ _ ha),
      fun a n => (foot.2.2.1 a n).trans (st.2.2.1 a n),?_⟩
    intro a ha
    refine (foot.2.2.2 _ ?_).trans (st.2.2.2 _ ha)
    unfold IdxDel.ARM64.owned
    rw [idx]
    rintro ⟨j,hj⟩
    exact ha (.inr ⟨_,j.isLt,hj⟩)
  · apply stackFinish e
    intro a ha
    rw [← m]
    apply foot.2.2.2
    unfold IdxDel.ARM64.owned
    rw [idx]
    rintro ⟨j,hj⟩
    exact (e.stackApart _ ha).2 ⟨_,j.isLt,hj⟩

end Libp2p.McDropTail.ARM64
