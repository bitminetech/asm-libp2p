import Proofs.GsReadyARM64Equal
import Proofs.GSAnnounceARM64Test
import Proofs.GSAnnounceARM64Begin
import Proofs.GSAnnounceARM64Called
import Proofs.GSAnnounceARM64Again
import Proofs.GSAnnounceARM64Restore
import Proofs.GSAnnounceARM64Middle
namespace Libp2p.GSAnnounce.ARM64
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
    (h : AtPC s t (b+24) m) (st : Saved s q m) (key : input t = input s)
    (pos : t.readReg64 .x2 = a) (cnt : t.readReg64 .x4 = word rs.length)
    (data : RowsAt b s q a rs m)
    (list : Peers a rs)
    (members : ∀ x ∈ rs, x ∈ q.rows) (limit : rs.length ≤ 65535) :
    ∃ u, Loop b s a rs t u ∧ Preserved s u ∧ ptr u = 0 ∧
      u.mem = finish b s a rs m ∧ Saved s q u.mem := by
  induction rs generalizing t a m with
  | nil =>
    obtain ⟨u,run,abi,status,mem⟩ := restore e h cnt st
    exact ⟨u,run,abi,status,mem,mem.symm ▸ st⟩
  | cons x xs ih =>
    rw [RowsAt] at data
    rw [Peers] at list
    obtain ⟨check,layout,tail⟩ := data
    have hx := members x (by simp)
    obtain ⟨topic,sub,flags,_,_⟩ := e.valid.slots x hx
    have nz : word (xs.length+1) ≠ 0 := by
      rw [List.length_cons] at limit
      unfold word
      bv_omega
    obtain ⟨v,invokeRun,⟨ip,live,stk,ctx,regs,fp,mem⟩,state,argPtr,link⟩ :=
      called e h st key topic sub flags pos cnt nz
    obtain ⟨entry,tag,fl,out⟩ := check v ip live stk link fp state argPtr mem ctx
    let w := GsReady.ARM64.finalState (b-8848) v
    have probeRun := GsReady.ARM64.observed_steps _ _ entry
    have trace : GsReady.ARM64.callTrace (b-8848) v = probeTrace b s a x := by
      unfold GsReady.ARM64.callTrace GsReady.ARM64.path GsReady.ARM64.accessClass probeTrace accessClass
      rw [tag,fl,show v.readReg64 .x0 = ptr s+a from state,show v.readReg64 .x1 = arg s from argPtr]
    obtain ⟨_,output,pc,liveW,stackW,env,keep⟩ := GsReady.ARM64.refinement _ _ entry
    have same : w.mem = checked s a x xs m := by
      refine output.trans ?_
      unfold GsReady.ARM64.referenceMemory GsReady.ARM64.result checked probe decision
      rw [tag,fl,out,show v.readReg64 .x1 = arg s from argPtr,mem]
    have hw : AtPC s w (b+96) (checked s a x xs m) :=
      ⟨pc.trans link,liveW,stackW.trans stk,env.trans ctx,fun i hi j k l =>
        (keep i (by simp; exact ⟨keepSmall hi 0 (by decide),keepSmall hi 2 (by decide)⟩)).trans (regs i hi j k l),
        (keep 29 (by decide)).trans fp,same⟩
    obtain ⟨d,p,c,value⟩ := probed st a x xs
    have nextStep : ∃ t' y, Segment b w (testTrace b s) t' ∧ Deliver b s x t' y ∧
        AtPC s y (b+116) (after b s a x xs m) ∧ Saved s q (after b s a x xs m) ∧
        peek (after b s a x xs m) (frame s+word 24) = a+184 ∧
        peek (after b s a x xs m) (frame s+word 32) = word xs.length := by
      by_cases skipRow : decision x = 0
      · obtain ⟨y,run,post⟩ := skip e hw d value skipRow
        simp only [Deliver,after,skipRow,if_true]
        exact ⟨y,y,run,rfl,post,d,p,c⟩
      obtain ⟨t',test,pre⟩ := proceed e hw d value skipRow
      obtain ⟨v',dispatchRun,⟨ip',live',stk',ctx',regs',fp',mem'⟩,state',arg',link'⟩ :=
        deliver e pre d d.state rfl
      have sendEntry := layout skipRow v' ip' live' stk' link' fp' state' arg' mem' ctx'
      obtain ⟨y,run,⟨pc',env',gr⟩,out',delta⟩ := callee sendEntry
      have result : y.mem = after b s a x xs m := by
        simp only [after,if_neg skipRow]
        exact out'.trans (sent x state' arg' stk' fp' link' mem')
      rw [footprint x state' arg' stk',mem',result] at delta
      have post : AtPC s y (b+116) (after b s a x xs m) :=
        ⟨pc'.trans link',(congrArg State.status env').trans live',(congrArg State.sp env').trans stk',
          env'.trans ctx',fun i hi j k l => (gr i hi).trans (regs' i hi j k l),
          (gr 29 (by decide)).trans fp',result⟩
      have ev := GSSendSub.ARM64.traceEq (s:=v') (t:=nested s) (b-4016) x state' arg' stk'
      refine ⟨t',y,test,?_,post,returned e st hx delta⟩
      rw [Deliver,if_neg skipRow]
      exact ⟨v',dispatchRun,run,ev⟩
    obtain ⟨t',y,test,body,post,next,p',c'⟩ := nextStep
    obtain ⟨z,back,hz,cur,num,req⟩ := again e post next p' c'
    obtain ⟨u,rest,kept,ok,last,saved⟩ :=
      ih hz next req cur num tail list.2 (fun x hx => members x (List.mem_cons_of_mem _ hx))
        (by simp at limit; omega)
    exact ⟨u,⟨v,w,t',y,z,invokeRun,probeRun,trace,test,body,back,rest⟩,kept,ok,last,saved⟩

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = 0 ∧ t.mem = result b s q ∧ Footprint s t q := by
  obtain ⟨v,init,h,key,pos,num⟩ := beginHeader e
  obtain ⟨t,run,abi,status,mem,st⟩ :=
    execute e h (initialSaved _ _) key pos num e.rows e.valid.peers (fun _ h => h) e.valid.count
  exact ⟨t,⟨v,init,run⟩,abi,status,mem,st.stable.1,st.stable.2.2.2⟩

end Libp2p.GSAnnounce.ARM64
