import Proofs.ScoreValidX86_64Begin
import Proofs.ScoreValidX86_64Start
import Proofs.ScoreValidX86_64Called
import Proofs.ScoreValidX86_64Resume
import Proofs.ScoreValidX86_64Again
import Proofs.ScoreValidX86_64Restore
import Proofs.ScoreValidX86_64Read
namespace Libp2p.ScoreValid.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Delivery} {xs : List Delivery}



theorem execute (e : Boundary r b s q) {a : Word}
    (h : AtPC s t (b+33) m) (st : Saved s q m)
    (pos : t.regs.rsi = a) (cnt : t.regs.rdx = word xs.length)
    (data : RowsAt r b s q.cfg a xs m t.mxcsr)
    (members : ∀ x ∈ xs, x ∈ q.rows) (limit : xs.length ≤ 13) :
    ∃ u, Loop r b s q.cfg a xs t u ∧ Preserved s u ∧ u.regs.rax = 0 ∧
      u.mem = finish b s q.cfg a xs m ∧ u.mxcsr = flags raised q.cfg xs t.mxcsr ∧ Saved s q u.mem := by
  induction xs generalizing t a m with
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
    have member := members x (by simp)
    obtain ⟨v,send,ip,live,regs,stk,mem,state,key,f⟩ :=
      called e h st pos cnt nz val rd (e.valid.slots _ member).1
    have entry := layout v ip live stk state key mem f
    obtain ⟨y,run,abi,_,out,raisedBits,_⟩ := ScoreDelivery.X86_64.verified entry
    obtain ⟨kept,pc,sp,ms⟩ := preserved abi
    have result : y.mem = after b s q.cfg a x xs m := by
      rw [out,ScoreDelivery.X86_64.result,state,mem]; rfl
    have flagsEq : y.mxcsr = raised t.mxcsr (charge q.cfg x) := by
      rw [ScoreDelivery.X86_64.FlagsResult,f] at raisedBits
      exact raisedBits
    obtain ⟨next,p,c⟩ := dataAfter e member st a xs
    have post : AtPC s y (b+78) (after b s q.cfg a x xs m) := by
      refine ⟨?_,ms,keepTrans regs kept,?_,result⟩
      · rw [pc,ret,mem,stk,save,write,readStored]
      · rw [sp,stk,slotEq]
    obtain ⟨z,back,hz,cur,num,sticky⟩ := again e post next p c
    have ff := sticky.trans flagsEq
    rw [← ff] at tail
    obtain ⟨u,rest,final,ok,last,exceptions,saved⟩ :=
      ih hz (by simpa [arg,word,BitVec.add_assoc] using packed next 32 0 (by decide)) cur num tail (fun x hx => members x (List.mem_cons_of_mem _ hx)) (by simp at limit; omega)
    rw [ff] at exceptions
    have matchEvents : ScoreDelivery.X86_64.events (b-12176) v (charge q.cfg x) =
        ScoreDelivery.X86_64.events (b-12176) (nested s) (charge q.cfg x) :=
      eventEq _ _ state key stk
    exact ⟨u,⟨v,y,z,send,run,matchEvents,back,rest⟩,final,ok,last,exceptions,saved⟩

theorem verified (e : Boundary r b s q) :
    ∃ u, Run r b s u q ∧ Preserved s u ∧ u.regs.rax = 0 ∧ u.mem = result b s q ∧
      u.mxcsr = flags raised q.cfg q.rows s.mxcsr ∧ Footprint s u q := by
  obtain ⟨v,initialRun,h,key,f⟩ := beginHeader e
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
  exact ⟨u,⟨v,w,initialRun,init,loop⟩,abi,ok,mem,exceptions,full saved⟩

end Libp2p.ScoreValid.X86_64
