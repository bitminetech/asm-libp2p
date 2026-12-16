import Proofs.SeenExpireX86_64Again
import Proofs.SeenExpireX86_64Begin
import Proofs.SeenExpireX86_64Called
import Proofs.SeenExpireX86_64Counted
import Proofs.SeenExpireX86_64Restore
import Proofs.SeenExpireX86_64Timed
namespace Libp2p.SeenExpire.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Row} {xs : List Row}


theorem sameEvents (b : Word) (h : Params s t) (sp : t.regs.rsp = frame s)
    (d : SeenDropTail.Request) :
    SeenDropTail.X86_64.events b t d = SeenDropTail.X86_64.events b (nested s) d := by
  obtain ⟨i,k,p,c⟩ := h
  simp only [SeenDropTail.X86_64.events,SeenDropTail.X86_64.prologue,IdxDel.X86_64.events,
    nested,i,k,p,c,sp]

theorem resume (a : Params s t) (k : Kept s t) (sp : t.regs.rsp = frame s)
    (ram : t.mem = save b s (prepare write s.regs.rsi x m))
    (abi : SeenDropTail.X86_64.Preserved t u)
    (mem : u.mem = SeenDropTail.X86_64.result t (dropRequest q.cfg x xs)) :
    AtPC s u (b+110) (after b s q.cfg x xs m) := by
  obtain ⟨keep,pc,stack,live⟩ := abi
  refine ⟨?_,live,?_,?_,?_⟩
  · rw [pc,SeenDropTail.X86_64.ret,sp,ram,save,write,readStored]
  · unfold Kept at k ⊢
    unfold SeenDropTail.X86_64.Kept at keep
    obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := k
    simpa only [k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10] using keep
  · rw [stack,sp,slotEq]
  · rw [mem,SeenDropTail.X86_64.result,a.1,a.2.2.2,ram]
    rfl

theorem execute (e : Boundary r b s q) (v : ValidRows q.cfg xs)
    (data : RowsAt r b s q.cfg xs m) (st : Saved s q m) (h : AtPC s t (b+23) m) :
    ∃ u, Loop r b s q.cfg xs t u ∧ Preserved s u ∧ u.regs.rax = 0 ∧
      u.mem = finish b s q.cfg xs m ∧ Saved s q u.mem := by
  induction xs generalizing t m with
  | nil =>
    change read m s.regs.rcx = 0 at data
    obtain ⟨w,run,hw,_⟩ := counted e h st data
    rw [if_pos rfl] at hw
    obtain ⟨u,last,abi,value,mem⟩ := restore e hw st
    exact ⟨u,by rw [Loop]; exact ⟨w,run,last⟩,abi,value,mem,mem.symm ▸ st⟩
  | cons x xs ih =>
    rw [ValidRows] at v
    rw [RowsAt] at data
    obtain ⟨valid,rest⟩ := v
    obtain ⟨num,fields,stamp,nested⟩ := data
    have nz : word (xs.length+1) ≠ 0 := by
      have used : xs.length + 1 ≤ q.cfg.capacity := valid.used
      have upper := e.valid.limit
      unfold SeenArgs.maxCapacity at upper
      unfold word
      bv_omega
    obtain ⟨a,first,ha,params,reg⟩ := counted e h st num
    rw [if_neg nz] at ha
    obtain ⟨w,clock,hw,args,slotNum⟩ := timed e ha st params valid reg fields stamp
    simp only [Loop,finish,reference]
    by_cases expiredNow : expired q.cfg x = true
    · rw [if_pos expiredNow] at hw
      obtain ⟨_,tail⟩ := rest expiredNow
      obtain ⟨layout,next⟩ := nested expiredNow
      obtain ⟨z0,send,ip,live,k,sp,ram,ax⟩ := called e hw st args slotNum
      have entry := layout z0 ip live sp ax.1 ax.2.1 ax.2.2.1 ax.2.2.2 ram
      obtain ⟨y,drop,abi,_,mem,foot⟩ := SeenDropTail.X86_64.verified entry
      have hy := resume (q:=q) ax k sp ram abi mem
      have st' := deleted st valid ax ram foot
      rw [hy.2.2.2.2] at st'
      obtain ⟨z,back,hz⟩ := again e hy st'
      obtain ⟨u,run,p,val,out,safe⟩ := ih tail next st' hz
      simp only [if_pos expiredNow]
      exact ⟨u,⟨a,w,first,clock,z0,y,z,send,drop,sameEvents _ ax sp _,back,run⟩,p,val,out,safe⟩
    · rw [if_neg expiredNow] at hw
      obtain ⟨u,last,abi,value,mem⟩ := restore e hw st
      simp only [if_neg expiredNow]
      exact ⟨u,⟨a,w,first,clock,last⟩,abi,value,mem,mem.symm ▸ st⟩

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = 0 ∧ t.mem = result b s q ∧ Footprint s t q := by
  obtain ⟨a,first,h⟩ := beginHeader e
  obtain ⟨t,loop,abi,status,mem,st⟩ := execute e e.valid.rows e.rows (unchanged _ _) h
  exact ⟨t,⟨a,first,loop⟩,abi,status,mem,full st⟩


end Libp2p.SeenExpire.X86_64
