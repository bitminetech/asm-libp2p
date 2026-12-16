import Proofs.ConnNewARM64Issue
import Proofs.ConnNewARM64Return
import Proofs.ConnNewARM64Publish
namespace Libp2p.ConnNew.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

theorem heapTrace_eq {w : State} (bp : ptr t = ptr w)
    (ba : arg t = arg w) (bo : out t = out w) :
    HeapAlloc.ARM64.events b t q.heap = HeapAlloc.ARM64.events b w q.heap := by
  have same : HeapAlloc.ARM64.record b t q.heap = HeapAlloc.ARM64.record b w q.heap := by
    funext x
    cases x <;> simp only [HeapAlloc.ARM64.record,HeapAlloc.ARM64.ptr,HeapAlloc.ARM64.arg,
      HeapAlloc.ARM64.out,ptr,arg,out] at bp ba bo ⊢ <;> simp only [bp,ba,bo]
  rw [HeapAlloc.ARM64.events,HeapAlloc.ARM64.events,same]

theorem tcp (e : CallBoundary b s q) (h : needsHeap q)
    (d : Live s t (b+76)) (mem : t.mem = checked s q) (args : Args s t q) :
    ∃ u, HeapRun b s q t u ∧ Live s u (if rx q = 0 then b+208 else b+152) ∧
      u.mem = pending s q ∧ (rx q ≠ 0 → Args s u q) := by
  obtain ⟨x,pre,lx,hx⟩ := issue e d mem args
  have entry := e.heapEntry h x hx
  obtain ⟨_,run,bp,ba,bo,sp,fp,link,mx⟩ := hx
  obtain ⟨y,r,abi,_,my,_⟩ := HeapAlloc.ARM64.verified entry
  have ly : Live s y (b+100) :=
    ⟨abi.1.trans link,(congrArg State.status abi.2.1).trans run,
      (congrArg State.sp abi.2.1).trans sp,(abi.2.2 29 (by decide)).trans fp,
      abi.2.1.trans lx.env,fun i hi ha hb hc => (abi.2.2 i hi).trans (lx.regs i hi ha hb hc)⟩
  have result : y.mem = buffer s q (checked s q) := by
    rw [my,HeapAlloc.ARM64.result,mx]
    change HeapAlloc.expected Memory.write64 (ptr x) (out x) _ _ = _
    rw [bp,bo]
    rfl
  obtain ⟨u,last,lu,mu,au⟩ := receiveHeap e ly result h.1
  refine ⟨u,?_,lu,mu,au⟩
  rw [HeapRun,if_pos h]
  exact ⟨x,y,pre,entry,heapTrace_eq (w:=heapState s) bp ba bo,r,last⟩

def Finish (b : Word) (s t : State) (q : Request) :=
  ∃ u v, HeapRun b s q t u ∧ (if offset q = 0 then u = v else Part b s q publishPath u v) ∧
    Live s v (b+208) ∧ v.mem = result s q ∧ Stable (Rest s q) (saved s) v.mem

theorem finish (e : CallBoundary b s q) (d : Live s t (resume b q))
    (mem : t.mem = checked s q) (args : slot q ≠ 0 → Args s t q) : Finish b s t q := by
  by_cases nz : slot q = 0
  · have no : ¬needsHeap q := fun h => h.1 nz
    have z : offset q = 0 := by simp [offset,nz]
    rw [resume,if_pos nz] at d
    refine ⟨t,t,by rw [HeapRun,if_neg no],by rw [if_pos z],d,?_,?_⟩
    · rw [result,reference,if_pos nz]; exact mem
    · rw [mem]; exact slotRest e.valid s
  rw [resume,if_neg nz] at d
  by_cases qu : quic q = 0
  · rw [if_pos qu] at d
    obtain ⟨u,r,l,m,a⟩ := tcp e ⟨nz,qu⟩ d mem (args nz)
    have eq : result s q =
        if rx q = 0 then pending s q else publish Memory.write64 (ptr s) q (pending s q) := by
      rw [result,reference,if_neg nz,if_neg (fun h => h qu)]
      unfold pending checked
      by_cases h : rx q = 0 <;> first | rw [if_pos h,if_pos h,if_pos h] | rw [if_neg h,if_neg h,if_neg h]
    by_cases fail : rx q = 0
    · rw [if_pos fail] at eq l
      exact ⟨u,u,r,by rw [if_pos (show offset q = 0 by simp [offset,qu,fail])],
        l,m.trans eq.symm,by rw [m]; exact pendingRest e nz⟩
    rw [if_neg fail] at eq l
    have later (i : Nat) (hi : i+8 ≤ 1592) :
        (pending s q).read64 (ptr s+word i) = s.mem.read64 (ptr s+word i) := by
      simp only [pending,if_neg fail]
      exact (beforeRow e nz i hi 128 (by decide) _).trans (heapFixed e i hi)
    obtain ⟨v,pub,lv,mv,st⟩ := publishRow e l m nz (a fail) (pendingRest e nz)
      ((later 704 (by decide)).trans e.fields.handshake) ((later 1584 (by decide)).trans e.fields.live)
    exact ⟨u,v,r,by rw [if_neg (show offset q ≠ 0 by rw [offset,if_neg (fun h => fail h.2)]; exact nz)]; exact pub,lv,mv.trans eq.symm,by rw [mv]; exact st⟩
  rw [if_neg qu] at d
  have no : ¬needsHeap q := fun h => qu h.2
  obtain ⟨v,pub,lv,mv,st⟩ := publishRow e d mem nz (args nz) (slotRest e.valid s)
    ((slotFixed e 704 (by decide)).trans e.fields.handshake)
    ((slotFixed e 1584 (by decide)).trans e.fields.live)
  refine ⟨t,v,by rw [HeapRun,if_neg no],by rw [if_neg (show offset q ≠ 0 by rw [offset,if_neg (fun h => qu h.1)]; exact nz)]; exact pub,lv,?_,by rw [mv]; exact st⟩
  rw [result,reference,if_neg nz,if_pos qu]; exact mv

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = 0 ∧ t.mem = result s q ∧ Footprint s t q := by
  obtain ⟨x,app,d,mem⟩ := lookup e
  obtain ⟨y,sel,live,eq,args⟩ := selectSlot e d mem
  obtain ⟨u,v,heap,pub,h,done,delta⟩ := finish e live eq args
  have st := allChanges delta
  obtain ⟨t,ret,abi,z,last⟩ := restore e h.pc h.running h.sp h.env h.regs st
    (keep0 e delta) (keep8 e delta)
  exact ⟨t,⟨x,y,u,v,start e,app,sel,heap,pub,ret⟩,abi,z,last.trans done,
    by unfold Footprint; rw [last]; exact ⟨st.1,st.2.2.2⟩⟩


end Libp2p.ConnNew.ARM64
