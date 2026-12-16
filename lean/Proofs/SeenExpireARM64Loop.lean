import Proofs.SeenExpireARM64Again
import Proofs.SeenExpireARM64Begin
import Proofs.SeenExpireARM64Called
import Proofs.SeenExpireARM64Counted
import Proofs.SeenExpireARM64Restore
import Proofs.SeenExpireARM64Timed
namespace Libp2p.SeenExpire.ARM64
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
variable {r : Row} {rs : List Row}


theorem sameEvents (b : Word) (h : Params s t) (d : SeenDropTail.Request) :
    SeenDropTail.ARM64.events b t d = SeenDropTail.ARM64.events b s d := by
  obtain ⟨i,k,p,c⟩ := h
  simp only [SeenDropTail.ARM64.events,SeenDropTail.ARM64.prologue,IdxDel.ARM64.events,
    IdxDel.ARM64.ptr,IdxDel.ARM64.arg,IdxDel.ARM64.input,ptr,arg,input,count,
    SeenDropTail.ARM64.ptr,SeenDropTail.ARM64.arg,SeenDropTail.ARM64.input,
    SeenDropTail.ARM64.count] at i k p c ⊢
  rw [i,k,p,c]

theorem resume (h : AtPC s t (b+45520) (prepare Memory.write64 (arg s) r m))
    (a : Params s t) (link : t.readReg64 .lr = b+112)
    (abi : SeenDropTail.ARM64.Preserved t u)
    (mem : u.mem = SeenDropTail.ARM64.result t (dropRequest q.cfg r rs)) :
    AtPC s u (b+112) (after s q.cfg r rs m) := by
  obtain ⟨_,live,sp,env,regs,fp,ram⟩ := h
  obtain ⟨pc,other,keep⟩ := abi
  refine ⟨pc.trans link, (congrArg State.status other).trans live, (congrArg State.sp other).trans sp,
    other.trans env, fun i hi x y z => (keep i hi).trans (regs i hi x y z),
    (keep 29#5 (by decide)).trans fp,?_⟩
  change u.mem = SeenDropTail.reference _ _ _ (ptr t) (count t) t.mem at mem
  rw [mem,a.1,a.2.2.2,ram]
  rfl

theorem execute (e : CallBoundary b s q) (v : ValidRows q.cfg rs)
    (data : RowsAt b s q.cfg rs m) (st : Saved s q m) (h : AtPC s t (b+24) m) :
    ∃ u, Loop b s q.cfg rs t u ∧ Preserved s u ∧ ptr u = 0 ∧
      u.mem = finish s q.cfg rs m ∧ Saved s q u.mem := by
  induction rs generalizing t m with
  | nil =>
    change m.read64 (count s) = 0 at data
    obtain ⟨w,run,hw,_⟩ := counted e h st data
    rw [if_pos rfl] at hw
    obtain ⟨u,last,abi,value,mem⟩ := restore e hw st
    exact ⟨u,by rw [Loop]; exact ⟨w,run,last⟩,abi,value,mem,mem.symm ▸ st⟩
  | cons r rs ih =>
    rw [ValidRows] at v
    rw [RowsAt] at data
    obtain ⟨valid,rest⟩ := v
    obtain ⟨num,fields,stamp,nested⟩ := data
    have nz : word (rs.length+1) ≠ 0 := by
      have used : rs.length + 1 ≤ q.cfg.capacity := valid.used
      have upper := e.valid.limit
      unfold SeenArgs.maxCapacity at upper
      unfold word
      bv_omega
    obtain ⟨a,first,ha,params,reg⟩ := counted e h st num
    rw [if_neg nz] at ha
    obtain ⟨w,clock,hw,args,slotNum⟩ := timed e ha st params valid reg fields stamp
    simp only [Loop,finish,reference]
    by_cases expiredNow : expired q.cfg r = true
    · rw [if_pos expiredNow] at hw
      obtain ⟨d,tail⟩ := rest expiredNow
      obtain ⟨layout,next⟩ := nested expiredNow
      obtain ⟨x,send,hx,ax,link⟩ := called e hw st args slotNum
      have entry := layout x hx.1 hx.2.1 hx.2.2.1 link ax.1 ax.2.1 ax.2.2.1 ax.2.2.2 hx.2.2.2.2.2.2
      obtain ⟨y,drop,abi,_,mem,_⟩ := SeenDropTail.ARM64.verified entry
      have hy := resume (q:=q) hx ax link abi mem
      have st' := deleted st valid d
      obtain ⟨z,back,hz⟩ := again e hy st'
      obtain ⟨u,run,p,val,out,safe⟩ := ih tail next st' hz
      simp only [if_pos expiredNow]
      exact ⟨u,⟨a,w,first,clock,x,y,z,send,drop,sameEvents _ ax _,back,run⟩,p,val,out,safe⟩
    · rw [if_neg expiredNow] at hw
      obtain ⟨u,last,abi,value,mem⟩ := restore e hw st
      simp only [if_neg expiredNow]
      exact ⟨u,⟨a,w,first,clock,last⟩,abi,value,mem,mem.symm ▸ st⟩

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = 0 ∧ t.mem = result s q ∧ Footprint s t q := by
  obtain ⟨a,first,h⟩ := beginHeader e
  obtain ⟨t,loop,abi,status,mem,st⟩ := execute e e.valid.rows e.rows (Stable.refl _ _) h
  exact ⟨t,⟨a,first,loop⟩,abi,status,mem,(full st).1,(full st).2.2.2⟩

end Libp2p.SeenExpire.ARM64
