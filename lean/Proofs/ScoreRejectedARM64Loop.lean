import Proofs.ScoreRejectedARM64Begin
import Proofs.ScoreRejectedARM64Start
import Proofs.ScoreRejectedARM64Called
import Proofs.ScoreRejectedARM64Resume
import Proofs.ScoreRejectedARM64Again
import Proofs.ScoreRejectedARM64Restore
import Proofs.ScoreRejectedARM64Read
namespace Libp2p.ScoreRejected.ARM64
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
variable {r : Delivery} {rs : List Delivery}



theorem execute (e : CallBoundary b s q) {a : Word}
    (h : AtPC s t (b+36) m) (st : Saved s q m)
    (pos : t.readReg64 .x2 = a) (cnt : t.readReg64 .x4 = word rs.length)
    (data : RowsAt b s q.cfg a rs m t.fpsr)
    (members : ∀ x ∈ rs, x ∈ q.rows) (limit : rs.length ≤ 13) :
    ∃ u, Loop b s q.cfg a rs t u ∧ Preserved s u ∧ ptr u = 0 ∧
      u.mem = finish s q.cfg a rs m ∧ u.fpsr = flags raised q.cfg rs t.fpsr ∧ Saved s q u.mem := by
  induction rs generalizing t a m with
  | nil =>
    obtain ⟨u,run,abi,status,mem,fp⟩ := restore e h cnt st
    exact ⟨u,run,abi,status,mem,fp,mem.symm ▸ st⟩
  | cons x xs ih =>
    rw [RowsAt] at data
    obtain ⟨val,rd,layout,tail⟩ := data
    have nz : word (xs.length+1) ≠ 0 := by
      rw [List.length_cons] at limit
      unfold word
      bv_omega
    obtain ⟨v,send,⟨ip,live,stk,ctx,regs,fp,mem,vec⟩,state,key,link,f⟩ :=
      called e h st pos cnt nz val rd
    have entry := layout v ip live stk link state key mem f ctx
    obtain ⟨y,run,abi,_,out,raisedBits,_⟩ := ScoreInvalid.ARM64.verified entry
    obtain ⟨pc,ms,sp,env,vregs,gr⟩ := preserved entry run abi
    have result : y.mem = after s q.cfg a x xs m := by
      rw [out,ScoreInvalid.ARM64.result,mem]
      change ScoreInvalid.ARM64.ptr v = ptr s at state
      rw [state]; rfl
    have flagsEq : y.fpsr = raised t.fpsr (charge q.cfg x) := by
      rw [ScoreInvalid.ARM64.FlagsResult,f] at raisedBits
      exact raisedBits
    obtain ⟨next,p,c⟩ := dataAfter e (members x (by simp)) st a xs
    have post : AtPC s y (b+76) (after s q.cfg a x xs m) :=
      ⟨pc.trans link,ms.trans live,sp.trans stk,env.trans ctx,
        fun i hi j k l => (gr i hi).trans (regs i hi j k l),
        (gr 29 (by decide)).trans fp,result,
        fun i z o => (vregs i z o).trans (vec i z o)⟩
    obtain ⟨z,back,hz,cur,num,sticky⟩ := again e post next p c
    have ff := sticky.trans flagsEq
    rw [← ff] at tail
    obtain ⟨u,rest,kept,ok,last,exceptions,saved⟩ :=
      ih hz next cur num tail (fun x hx => members x (List.mem_cons_of_mem _ hx)) (by simp at limit; omega)
    rw [ff] at exceptions
    have matchEvents : ScoreInvalid.ARM64.events (b+2784) v (charge q.cfg x) =
        ScoreInvalid.ARM64.events (b+2784) (inner s) (charge q.cfg x) :=
      eventEq _ _ state key
    exact ⟨u,⟨v,y,z,send,run,matchEvents,back,rest⟩,kept,ok,last,exceptions,saved⟩

theorem verified (e : CallBoundary b s q) :
    ∃ u, Run b s u q ∧ Preserved s u ∧ ptr u = 0 ∧ u.mem = result s q ∧
      u.fpsr = flags raised q.cfg q.rows s.fpsr ∧ Footprint s u q := by
  obtain ⟨v,initialRun,h,f,key⟩ := beginHeader e
  obtain ⟨w,init,hw,pos,num,fw⟩ := start e h key
  have d : Saved s q (spills s) := unchanged _ _
  have st : Saved s q (started s q.cfg) := by
    have z := packed (packed d 24 (word q.cfg.topic) (by decide)) 32 1 (by decide)
    simpa [started,initRequest,arg,word,BitVec.add_assoc] using z
  have data := e.rows
  rw [← f,← fw] at data
  obtain ⟨u,loop,abi,ok,mem,exceptions,saved⟩ :=
    execute e hw st pos num data (fun _ z => z) e.valid.count
  rw [fw,f] at exceptions
  exact ⟨u,⟨v,w,initialRun,init,loop⟩,abi,ok,mem,exceptions,(full saved).1,(full saved).2.2.2⟩

end Libp2p.ScoreRejected.ARM64
