import Proofs.GossipOutReadyARM64Extend
import Proofs.GossipOutReadyARM64Enter
import Proofs.GSSendExtARM64Equal
import Proofs.GossipOutReadyARM64Test
import Proofs.GossipOutReadyARM64Begin
import Proofs.GossipOutReadyARM64Called
import Proofs.GossipOutReadyARM64Again
import Proofs.GossipOutReadyARM64Restore
import Proofs.GossipOutReadyARM64Middle
namespace Libp2p.GossipOutReady.ARM64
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
variable {r : Entry} {rs : List Entry}
theorem execute (e : CallBoundary b s q) {a : Word}
    (h : AtPC s t (b+72) m) (st : Saved s q m) (key : input t = input s)
    (pos : t.readReg64 .x2 = a) (cnt : t.readReg64 .x4 = word rs.length)
    (data : RowsAt b s q a rs m)
    (list : Topics a rs)
    (members : ∀ x ∈ rs, x ∈ q.rows) (limit : rs.length ≤ 4096)
    (span : a.toNat + 456 * rs.length ≤ q.size) :
    ∃ u, Loop b s a rs t u ∧ Preserved s u ∧ ptr u = 0 ∧
      u.mem = finish b s a rs m ∧ Saved s q u.mem := by
  induction rs generalizing t a m with
  | nil =>
    obtain ⟨u,run,abi,status,mem⟩ := restore e h cnt st
    exact ⟨u,run,abi,status,mem,mem.symm ▸ st⟩
  | cons x xs ih =>
    rw [RowsAt] at data
    rw [Topics] at list
    obtain ⟨gu,gf,used,flags,layout,tail⟩ := data
    have hx := members x (by simp)
    obtain ⟨peer,sub,_,_⟩ := e.valid.slots x hx
    have nz : word (xs.length+1) ≠ 0 := by
      rw [List.length_cons] at limit
      unfold word
      bv_omega
    simp only [List.length_cons] at span
    have fit := e.valid.table.2.2.2
    have nextBound : (a+456).toNat + 456*xs.length ≤ q.size := by
      rw [BitVec.toNat_add,show (456 : Word).toNat = 456 by rfl]
      omega
    obtain ⟨v,invokeRun,hv⟩ := called e h st key peer sub pos cnt nz (by omega) gu gf used flags
    obtain ⟨d,p,c⟩ := savedPrepare st a x xs
    rw [checkedEq] at d p c
    have nextStep : ∃ y, Deliver b s x v y ∧
        AtPC s y (b+172) (after b s a x xs m) ∧ Saved s q (after b s a x xs m) ∧
        peek (after b s a x xs m) (frame s+word 24) = a+456 ∧
        peek (after b s a x xs m) (frame s+word 32) = word xs.length := by
      by_cases skipRow : decision x = 0
      · rw [if_pos skipRow] at hv
        simp only [Deliver,after,if_pos skipRow]
        exact ⟨v,rfl,hv,d,p,c⟩
      rw [if_neg skipRow] at hv
      obtain ⟨v',dispatchRun,⟨ip',live',stk',ctx',regs',fp',mem'⟩,state',arg',link'⟩ :=
        deliver e hv d d.state rfl
      have sendEntry := layout skipRow v' ip' live' stk' link' fp' state' arg' mem' ctx'
      obtain ⟨y,run,⟨pc',env',gr⟩,out',delta⟩ := callee sendEntry
      have result : y.mem = after b s a x xs m := by
        simp only [after,if_neg skipRow]
        exact out'.trans (sent x state' arg' stk' fp' link' mem')
      rw [footprint x.sub state' arg' stk',mem',result] at delta
      have post : AtPC s y (b+172) (after b s a x xs m) :=
        ⟨pc'.trans link',(congrArg State.status env').trans live',(congrArg State.sp env').trans stk',
          env'.trans ctx',fun i hi j k l => (gr i hi).trans (regs' i hi j k l),
          (gr 29 (by decide)).trans fp',result⟩
      have ev := GSSendSub.ARM64.traceEq (s:=v') (t:=nested s) (b-3632) x.sub state' arg' stk'
      refine ⟨y,?_,post,returned e st hx delta⟩
      rw [Deliver,if_neg skipRow]
      exact ⟨v',dispatchRun,run,ev⟩
    obtain ⟨y,body,post,next,p',c'⟩ := nextStep
    obtain ⟨z,back,hz,cur,num,req⟩ := again e post next p' c'
    obtain ⟨u,rest,kept,ok,last,saved⟩ :=
      ih hz next req cur num tail list.2 (fun x hx => members x (List.mem_cons_of_mem _ hx))
        (by simp at limit; omega) nextBound
    exact ⟨u,⟨v,y,z,invokeRun,body,back,rest⟩,kept,ok,last,saved⟩

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = 0 ∧ t.mem = result b s q ∧ Footprint s t q := by
  obtain ⟨i,init,hi,key⟩ := beginHeader e
  obtain ⟨j,ext,hj,saved⟩ := extendPeer e hi key
  obtain ⟨v,entry,h,pos,num,req⟩ := enterLoop e hj saved
  obtain ⟨t,run,abi,status,mem,st⟩ :=
    execute e h saved req pos num e.rows e.valid.topics (fun _ h => h) e.valid.count e.valid.table.2.2.1
  exact ⟨t,⟨i,j,v,init,ext,entry,run⟩,abi,status,mem,st.stable.1,st.stable.2.2.2⟩

end Libp2p.GossipOutReady.ARM64
