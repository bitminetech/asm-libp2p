import Proofs.GossipOutReadyX86_64Extend
import Proofs.GossipOutReadyX86_64Enter
import Proofs.GSSendExtX86_64Equal
import Proofs.GossipOutReadyX86_64Test
import Proofs.GossipOutReadyX86_64Begin
import Proofs.GossipOutReadyX86_64Called
import Proofs.GossipOutReadyX86_64Again
import Proofs.GossipOutReadyX86_64Restore
import Proofs.GossipOutReadyX86_64Middle
namespace Libp2p.GossipOutReady.X86_64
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
    (h : AtPC s t (b+71) m) (st : Saved s q m) (key : t.regs.rsi = s.regs.rsi)
    (pos : t.regs.rdx = a) (cnt : t.regs.r8 = word xs.length)
    (data : RowsAt r b s q a xs m)
    (list : Topics a xs)
    (members : ∀ x ∈ xs, x ∈ q.rows) (limit : xs.length ≤ 4096)
    (span : a.toNat + 456 * xs.length ≤ q.size) :
    ∃ u, Loop r b s a xs t u ∧ Preserved s u ∧ u.regs.rax = 0 ∧
      u.mem = finish b s a xs m ∧ Saved s q u.mem := by
  induction xs generalizing t a m with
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
    have nextStep : ∃ y, Deliver r b s x v y ∧
        AtPC s y (b+188) (after b s a x xs m) ∧ Saved s q (after b s a x xs m) ∧
        peek (after b s a x xs m) (frame s+word 24) = a+456 ∧
        peek (after b s a x xs m) (frame s+word 32) = word xs.length := by
      by_cases skipRow : decision x = 0
      · rw [if_pos skipRow] at hv
        simp only [Deliver,after,if_pos skipRow]
        exact ⟨v,rfl,hv,d,p,c⟩
      rw [if_neg skipRow] at hv
      obtain ⟨v',dispatchRun,ip',live',regs',stk',mem',state',arg'⟩ := deliver e hv d d.state rfl
      have sendEntry := layout skipRow v' ip' live' stk' state' arg' mem'
      obtain ⟨y,run,⟨saved,pc',sp',ok⟩,_,out',delta⟩ := GSSendSub.X86_64.verified sendEntry
      have result : y.mem = after b s a x xs m := by
        simp only [after,if_neg skipRow,out']
        exact sent (s:={nested s with mem := save b s (checked s a x xs m)})
          _ x.sub state' arg' mem' stk'
      unfold GSSendSub.X86_64.Footprint at delta
      rw [footprint (s:=nested s) x.sub state' arg' stk',mem',result] at delta
      rw [GSSendSub.X86_64.ret,mem',stk',save,write,readStored] at pc'
      rw [stk'] at sp'
      have post : AtPC s y (b+188) (after b s a x xs m) :=
        ⟨pc',ok,compose regs' saved,sp',result⟩
      have ev := GSSendSub.X86_64.traceEq (s:=v') (t:=nested s) (b-3712) x.sub state' arg' stk'
      refine ⟨y,?_,post,returned e st hx delta⟩
      rw [Deliver,if_neg skipRow]
      exact ⟨v',dispatchRun,run,ev⟩
    obtain ⟨y,body,post,next,p',c'⟩ := nextStep
    obtain ⟨z,back,hz,cur,num,req⟩ := again e post next p' c'
    obtain ⟨u,rest,kept,ok,last,saved⟩ :=
      ih hz next req cur num tail list.2 (fun x hx => members x (List.mem_cons_of_mem _ hx))
        (by simp at limit; omega) nextBound
    exact ⟨u,⟨v,y,z,invokeRun,body,back,rest⟩,kept,ok,last,saved⟩

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = 0 ∧ t.mem = result b s q ∧ Footprint s t q := by
  obtain ⟨i,init,hi,key⟩ := beginHeader e
  obtain ⟨j,ext,hj,saved⟩ := extendPeer e hi key
  obtain ⟨v,entry,h,pos,num,req⟩ := enterLoop e hj saved
  obtain ⟨t,run,abi,status,mem,st⟩ :=
    execute e h saved req pos num e.rows e.valid.topics (fun _ h => h) e.valid.count e.valid.table.2.2.1
  exact ⟨t,⟨i,j,v,init,ext,entry,run⟩,abi,status,mem,st.stable⟩


end Libp2p.GossipOutReady.X86_64
