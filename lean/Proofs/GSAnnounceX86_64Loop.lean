import Proofs.GsReadyX86_64Equal
import Proofs.GSAnnounceX86_64Test
import Proofs.GSAnnounceX86_64Begin
import Proofs.GSAnnounceX86_64Called
import Proofs.GSAnnounceX86_64Again
import Proofs.GSAnnounceX86_64Restore
import Proofs.GSAnnounceX86_64Middle
namespace Libp2p.GSAnnounce.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Entry} {xs : List Entry}
theorem execute (e : Boundary r b s q) {a : Word}
    (h : AtPC s t (b+20) m) (st : Saved s q m) (key : t.regs.rsi = s.regs.rsi)
    (pos : t.regs.rdx = a) (cnt : t.regs.r8 = word xs.length)
    (data : RowsAt r b s q a xs m)
    (list : Peers a xs)
    (members : ∀ x ∈ xs, x ∈ q.rows) (limit : xs.length ≤ 65535) :
    ∃ u, Loop r b s a xs t u ∧ Preserved s u ∧ u.regs.rax = 0 ∧
      u.mem = finish b s a xs m ∧ Saved s q u.mem := by
  induction xs generalizing t a m with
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
    obtain ⟨v,invokeRun,ip,live,regs,stk,mem,state,argPtr⟩ :=
      called e h st key topic sub flags pos cnt nz
    obtain ⟨entry,tag,fl,out⟩ := check v ip live stk state argPtr mem
    let w := GsReady.X86_64.finalState v
    have probeRun := GsReady.X86_64.observed_steps _ _ entry
    have trace : GsReady.X86_64.callTrace (b-8800) v = probeTrace b s a x := by
      unfold GsReady.X86_64.callTrace GsReady.X86_64.path GsReady.X86_64.accessClass probeTrace accessClass
      rw [tag,fl,state,argPtr,stk]
    obtain ⟨_,output,pc,stackW,liveW,gr,env,_⟩ := GsReady.X86_64.refinement _ _ entry
    have same : w.mem = checked b s a x xs m := by
      refine output.trans ?_
      unfold GsReady.X86_64.referenceMemory GsReady.X86_64.result checked probe decision
      rw [tag,fl,out,argPtr,mem]
      rfl
    rw [mem,stk,saveProbe,write,readStored] at pc
    rw [stk] at stackW
    have hw : AtPC s w (b+104) (checked b s a x xs m) := by
      refine ⟨pc,liveW,?_,stackW,same⟩
      simp only [VarintLength.X86_64.ambient,Prod.mk.injEq] at env
      obtain ⟨fs,gs,xmm,mx,mmx⟩ := env
      obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
      exact ⟨(gr .rbx (by simp)).trans k0,(gr .rbp (by simp)).trans k1,
        (gr .r12 (by simp)).trans k2,(gr .r13 (by simp)).trans k3,
        (gr .r14 (by simp)).trans k4,(gr .r15 (by simp)).trans k5,
        fs.trans k6,gs.trans k7,xmm.trans k8,mx.trans k9,mmx.trans k10⟩
    obtain ⟨d,p,c,value⟩ := probed st b a x xs
    have nextStep : ∃ t' y, Segment r b w (testTrace b s) t' ∧ Deliver r b s x t' y ∧
        AtPC s y (b+128) (after b s a x xs m) ∧ Saved s q (after b s a x xs m) ∧
        peek (after b s a x xs m) (frame s+word 24) = a+184 ∧
        peek (after b s a x xs m) (frame s+word 32) = word xs.length := by
      by_cases skipRow : decision x = 0
      · obtain ⟨y,run,post⟩ := skip e hw d value skipRow
        simp only [Deliver,after,skipRow,if_true]
        exact ⟨y,y,run,rfl,post,d,p,c⟩
      obtain ⟨t',test,pre⟩ := proceed e hw d value skipRow
      obtain ⟨v',dispatchRun,ip',live',regs',stk',mem',state',arg'⟩ := deliver e pre d d.state rfl
      have sendEntry := layout skipRow v' ip' live' stk' state' arg' mem'
      obtain ⟨y,run,⟨saved,pc',sp',ok⟩,_,out',delta⟩ := GSSendSub.X86_64.verified sendEntry
      have result : y.mem = after b s a x xs m := by
        simp only [after,if_neg skipRow,out']
        exact sent (s:={nested s with mem := save b s (checked b s a x xs m)})
          _ x state' arg' mem' stk'
      unfold GSSendSub.X86_64.Footprint at delta
      rw [footprint (s:=nested s) x state' arg' stk',mem',result] at delta
      rw [GSSendSub.X86_64.ret,mem',stk',save,write,readStored] at pc'
      rw [stk'] at sp'
      have post : AtPC s y (b+128) (after b s a x xs m) :=
        ⟨pc',ok,compose regs' saved,sp',result⟩
      have ev := GSSendSub.X86_64.traceEq (s:=v') (t:=nested s) (b-4112) x state' arg' stk'
      refine ⟨t',y,test,?_,post,returned e st hx delta⟩
      rw [Deliver,if_neg skipRow]
      exact ⟨v',dispatchRun,run,ev⟩
    obtain ⟨t',y,test,body,post,next,p',c'⟩ := nextStep
    obtain ⟨z,back,hz,cur,num,req⟩ := again e post next p' c'
    obtain ⟨u,rest,kept,ok,last,saved⟩ :=
      ih hz next req cur num tail list.2 (fun x hx => members x (List.mem_cons_of_mem _ hx))
        (by simp at limit; omega)
    exact ⟨u,⟨v,w,t',y,z,invokeRun,probeRun,trace,test,body,back,rest⟩,kept,ok,last,saved⟩

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = 0 ∧ t.mem = result b s q ∧ Footprint s t q := by
  obtain ⟨v,init,h,key,pos,num⟩ := beginHeader e
  obtain ⟨t,run,abi,status,mem,st⟩ :=
    execute e h (initialSaved _ _) key pos num e.rows e.valid.peers (fun _ h => h) e.valid.count
  exact ⟨t,⟨v,init,run⟩,abi,status,mem,st.stable⟩


end Libp2p.GSAnnounce.X86_64
