import Proofs.McShiftARM64Again
import Proofs.McShiftARM64Begin
import Proofs.McShiftARM64Called
import Proofs.McShiftARM64Counted
import Proofs.McShiftARM64Restore
import Proofs.McShiftARM64Timed
namespace Libp2p.McShift.ARM64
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


theorem eventEq {x y : State} (b : Word) (d : McDropTail.Request)
    (a : ptr x = ptr y) (k : McDropTail.ARM64.arg x = McDropTail.ARM64.arg y)
    (h : x.sp = y.sp) :
    McDropTail.ARM64.events b x d = McDropTail.ARM64.events b y d := by
  change McDropTail.ARM64.ptr x = McDropTail.ARM64.ptr y at a
  simp only [McDropTail.ARM64.events,McDropTail.ARM64.startTrace,McDropTail.ARM64.emptyTrace,
    McDropTail.ARM64.firstTrace,McDropTail.ARM64.middleTrace,McDropTail.ARM64.lastTrace,
    McDropTail.ARM64.freeTrace,McDropTail.ARM64.delTrace,McDropTail.ARM64.frame,a,k,h]

theorem sameEvents (b : Word) (h : Packed s t) (sp : t.sp = frame s) (d : McDropTail.Request) :
    McDropTail.ARM64.events b t d = McDropTail.ARM64.events b (inner s) d :=
  eventEq _ _ h.1 h.2 sp

theorem resultStable {d : McDropTail.Request} (e : McDropTail.ARM64.CallBoundary b s d)
    (h : d.used ≠ 0) :
    Stable (McDropTail.ARM64.owned s d) s.mem (McDropTail.ARM64.result b s d) := by
  obtain ⟨x,_,hx⟩ := McDropTail.ARM64.first e h
  obtain ⟨y,_,hy⟩ := McDropTail.ARM64.free e h hx
  obtain ⟨z,_,hz⟩ := McDropTail.ARM64.middle e h hy
  obtain ⟨v,_,_,_,_,mem,st,_⟩ := McDropTail.ARM64.delete e h hz
  rw [← mem]
  exact st

theorem resume (h : AtPC s t (b-45280) (prepare Memory.write64 (arg s) q.cfg r m))
    (a : Packed s t) (link : t.readReg64 .lr = b+124)
    (abi : McDropTail.ARM64.Preserved t u)
    (mem : u.mem = McDropTail.ARM64.result (b-45280) t (dropRequest q.cfg r rs)) :
    AtPC s u (b+124) (after b s q.cfg r rs m) := by
  obtain ⟨_,live,sp,env,regs,fp,ram⟩ := h
  obtain ⟨pc,other,keep⟩ := abi
  refine ⟨pc.trans link, (congrArg State.status other).trans live, (congrArg State.sp other).trans sp,
    other.trans env, fun i hi x y z => (keep i hi).trans (regs i hi x y z),
    (keep 29#5 (by decide)).trans fp,?_⟩
  obtain ⟨p,k⟩ := a
  change McDropTail.ARM64.ptr t = ptr s at p
  have spill : McDropTail.ARM64.spill t = free s := by
    funext a
    simp only [McDropTail.ARM64.spill,McDropTail.ARM64.frame,sp,p,k,free]
    rfl
  rw [mem]
  simp only [spill,McDropTail.ARM64.result,McDropTail.ARM64.saved,McDropTail.ARM64.spill,
    McDropTail.ARM64.frame,sp,p,k,fp,link,ram]
  rfl

theorem execute (e : CallBoundary b s q) (v : ValidRows q.cfg rs)
    (data : RowsAt b s q.cfg rs m) (st : Saved s q m) (h : AtPC s t (b+12) m) :
    ∃ u, Loop b s q.cfg rs t u ∧ Preserved s u ∧ ptr u = 0 ∧
      u.mem = finish b s q.cfg rs m ∧ Saved s q u.mem ∧
      (schedule b s q.cfg rs).length ≤ 10 + (1000 + 1000*(2*q.cfg.capacity))*rs.length := by
  induction rs generalizing t m with
  | nil =>
    change m.read64 (count s) = 0 at data
    obtain ⟨w,run,hw,_⟩ := counted e h st data
    rw [if_pos rfl] at hw
    obtain ⟨u,last,abi,value,mem⟩ := restore e hw st
    exact ⟨u,by rw [Loop]; exact ⟨w,run,last⟩,abi,value,mem,mem.symm ▸ st,by simp [schedule,inspectCount,epilogue]⟩
  | cons r rs ih =>
    rw [ValidRows] at v
    rw [RowsAt] at data
    obtain ⟨valid,rest⟩ := v
    obtain ⟨num,fields,stamp,readable,nested⟩ := data
    have nz : word (rs.length+1) ≠ 0 := by
      have used : rs.length + 1 ≤ q.cfg.capacity := valid.used
      have upper := valid.upper
      unfold McArgs.maxCapacity at upper
      unfold word
      bv_omega
    obtain ⟨a,first,ha,params,reg⟩ := counted e h st num
    rw [if_neg nz] at ha
    obtain ⟨i,loc,hi,ri⟩ := locate e ha st params valid reg fields
    obtain ⟨w,cmp,hw,args⟩ := timed e hi st ri fields stamp readable
    have clock : Segment b a (inspectTime b s q.cfg r) w := loc.append cmp
    simp only [Loop,finish,reference]
    by_cases expiredNow : expired q.cfg r = true
    · rw [if_pos expiredNow] at hw
      obtain ⟨payload,pr,layout,next⟩ := nested expiredNow
      obtain ⟨x,send,hx,ax,link⟩ := called e hw st args payload pr
      obtain ⟨entry,incl⟩ := layout x hx.1 hx.2.1 hx.2.2.1 link ax.1 ax.2 hx.2.2.2.2.2.2
      obtain ⟨y,drop,abi,_,mem,_⟩ := McDropTail.ARM64.verified entry
      have hy := resume (q:=q) hx ax link abi mem
      have st' : Saved s q (after b s q.cfg r rs m) := by
        rw [← hy.2.2.2.2.2.2,mem]
        have stable := resultStable entry (by simp [dropRequest])
        rw [hx.2.2.2.2.2.2] at stable
        exact thenWrite (adjusted st r) (widen stable incl)
      obtain ⟨z,back,hz⟩ := again e hy st'
      obtain ⟨u,run,p,val,out,safe,bd⟩ := ih (rest expiredNow) next st' hz
      have entryTrace := sameEvents (b-45280) ax hx.2.2.1 (dropRequest q.cfg r rs)
      simp only [if_pos expiredNow]
      refine ⟨u,⟨a,w,first,clock,x,y,z,send,drop,entryTrace,back,run⟩,p,val,out,safe,?_⟩
      have limit := McDropTail.ARM64.bound entry
      have slots : (dropRequest q.cfg r rs).del.slots = 2*q.cfg.capacity := entry.valid.slots
      rw [entryTrace,slots] at limit
      simp only [schedule,if_pos expiredNow,inspectCount,inspectTime,takeRow,readIndex,readBase,
        loadIndex,wrapIndex,loadBase,mulBase,compareWindow,invoke,List.length_append,List.length_cons,
        List.length_nil,Nat.mul_succ]
      omega
    · rw [if_neg expiredNow] at hw
      obtain ⟨u,last,abi,value,mem⟩ := restore e hw st
      simp only [if_neg expiredNow]
      refine ⟨u,⟨a,w,first,clock,last⟩,abi,value,mem,mem.symm ▸ st,?_⟩
      simp only [schedule,if_neg expiredNow,inspectCount,inspectTime,takeRow,readIndex,readBase,
        loadIndex,wrapIndex,loadBase,mulBase,compareWindow,epilogue,List.length_append,List.length_cons,
        List.length_nil,Nat.mul_succ]
      omega

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = 0 ∧ t.mem = result b s q ∧ Footprint s t q := by
  obtain ⟨a,first,h⟩ := beginHeader e
  obtain ⟨t,loop,abi,status,mem,st,_⟩ := execute e e.valid.rows e.rows (Stable.refl _ _) h
  exact ⟨t,⟨a,first,loop⟩,abi,status,mem,(full st).1,(full st).2.2.2⟩

end Libp2p.McShift.ARM64
