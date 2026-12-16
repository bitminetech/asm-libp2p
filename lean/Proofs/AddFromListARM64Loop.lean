import Proofs.AddFromListARM64Begin
import Proofs.AddFromListARM64Called
import Proofs.AddFromListARM64Again
import Proofs.AddFromListARM64Restore
import Proofs.AddFromListARM64Middle
namespace Libp2p.AddFromList.ARM64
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
    (h : AtPC s t (b+20) m) (st : Saved s q m) (key : input t = input s)
    (pos : t.readReg64 .x2 = a) (cnt : t.readReg64 .x4 = word rs.length)
    (data : RowsAt b s q a rs m)
    (list : Peers (fun p => (s.mem.read32 p).zeroExtend 64) a rs)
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
    obtain ⟨rd,span,layout,tail⟩ := data
    have hx := members x (by simp)
    obtain ⟨_,topic,now,_,_⟩ := e.valid.slots x hx
    have nz : word (xs.length+1) ≠ 0 := by
      rw [List.length_cons] at limit
      unfold word
      bv_omega
    have load : m.read32 a = s.mem.read32 a :=
      PeerEvict.ARM64.agreeRead32 _ _ _ fun i hi => st.stable.2.2.2 _ fun z =>
        (e.separate _ z).2.2.2 (span i hi)
    have val : (m.read32 a).zeroExtend 64 = word x.peer := by rw [load]; exact list.1
    obtain ⟨v,send,⟨ip,live,stk,ctx,regs,fp,mem⟩,state,argPtr,link⟩ :=
      called e h st key topic now pos cnt nz val (st.stable.2.1 _ _ rd)
    have entry := layout v ip live stk link fp state argPtr mem ctx
    obtain ⟨y,run,⟨pc,env,gr⟩,out,d⟩ := callee entry
    have result : y.mem = after b s a x xs m :=
      out.trans (sent x state argPtr stk fp link mem)
    rw [footprint x state argPtr stk,mem,result] at d
    have delta : Stable (MeshAdd.ARM64.owned (nested s) x) (prepared s a x xs m)
        (after b s a x xs m) := d
    obtain ⟨next,p,c⟩ := returned e st hx delta
    have post : AtPC s y (b+76) (after b s a x xs m) :=
      ⟨pc.trans link,(congrArg State.status env).trans live,(congrArg State.sp env).trans stk,
        env.trans ctx,fun i hi j k l => (gr i hi).trans (regs i hi j k l),
        (gr 29 (by decide)).trans fp,result⟩
    obtain ⟨z,back,hz,cur,num,req⟩ := again e post next p c
    obtain ⟨u,rest,kept,ok,last,saved⟩ :=
      ih hz next req cur num tail list.2 (fun x hx => members x (List.mem_cons_of_mem _ hx))
        (by simp at limit; omega)
    have ev := MeshAdd.ARM64.traceEq (s:=v) (t:=nested s) (b-28128) x state argPtr stk
    exact ⟨u,⟨v,y,z,send,run,ev,back,rest⟩,kept,ok,last,saved⟩

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = 0 ∧ t.mem = result b s q ∧ Footprint s t q := by
  obtain ⟨v,init,h,key,pos,num⟩ := beginHeader e
  obtain ⟨t,run,abi,status,mem,st⟩ :=
    execute e h (initialSaved _ _) key pos num e.rows e.slots (fun _ h => h) e.valid.count
  exact ⟨t,⟨v,init,run⟩,abi,status,mem,st.stable.1,st.stable.2.2.2⟩

end Libp2p.AddFromList.ARM64
