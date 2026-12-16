import Proofs.AddFromListX86_64Begin
import Proofs.AddFromListX86_64Called
import Proofs.AddFromListX86_64Again
import Proofs.AddFromListX86_64Restore
import Proofs.AddFromListX86_64Middle
namespace Libp2p.AddFromList.X86_64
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
    (h : AtPC s t (b+17) m) (st : Saved s q m) (key : t.regs.rsi = s.regs.rsi)
    (pos : t.regs.rdx = a) (cnt : t.regs.r8 = word xs.length)
    (data : RowsAt r b s q a xs m)
    (list : Peers (s.mem.readSize .d) a xs)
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
    obtain ⟨rd,span,layout,tail⟩ := data
    have hx := members x (by simp)
    obtain ⟨small,topic,now,_,_⟩ := e.valid.slots x hx
    have nz : word (xs.length+1) ≠ 0 := by
      rw [List.length_cons] at limit
      unfold word
      bv_omega

    have val := (readList e st.stable span).trans list.1
    obtain ⟨v,send,ip,live,regs,stk,mem,state,argPtr⟩ :=
      called e h st key topic now pos cnt nz val rd small
    have entry := layout v ip live stk state argPtr mem
    obtain ⟨y,run,⟨saved,pc,sp,ok⟩,_,out,d⟩ := MeshAdd.X86_64.verified entry
    have result : y.mem = after b s a x xs m := by
      rw [out]
      exact sent (s:={nested s with mem := save b s (prepare write (frame s) a x xs m)})
        _ x state argPtr mem stk
    unfold MeshAdd.X86_64.Footprint at d
    rw [footprint (s:=nested s) x state argPtr stk,mem,result] at d
    have delta : Stable (MeshAdd.X86_64.owned (nested s) x) (save b s (prepared s a x xs m))
        (after b s a x xs m) := by
      simpa only [prepared,prepare,poke,word] using d
    obtain ⟨next,p,c⟩ := returned e st hx delta
    rw [MeshAdd.X86_64.ret,mem,stk,save,write,readStored] at pc
    rw [stk] at sp
    have post : AtPC s y (b+78) (after b s a x xs m) := ⟨pc,ok,compose regs saved,sp,result⟩
    obtain ⟨z,back,hz,cur,num,req⟩ := again e post next p c
    obtain ⟨u,rest,kept,ok,last,saved⟩ :=
      ih hz next req cur num tail list.2 (fun x hx => members x (List.mem_cons_of_mem _ hx))
        (by simp at limit; omega)
    have ev := MeshAdd.X86_64.traceEq (s:=v) (t:=nested s) (b-30048) x state argPtr stk
    exact ⟨u,⟨v,y,z,send,run,ev,back,rest⟩,kept,ok,last,saved⟩

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = 0 ∧ t.mem = result b s q ∧ Footprint s t q := by
  obtain ⟨v,init,h,key,pos,num⟩ := beginHeader e
  obtain ⟨t,run,abi,status,mem,st⟩ :=
    execute e h (initialSaved _ _) key pos num e.rows e.slots (fun _ h => h) e.valid.count
  exact ⟨t,⟨v,init,run⟩,abi,status,mem,st.stable⟩


end Libp2p.AddFromList.X86_64
