import Proofs.McShiftX86_64Again
import Proofs.McShiftX86_64Begin
import Proofs.McShiftX86_64Called
import Proofs.McShiftX86_64Counted
import Proofs.McShiftX86_64Restore
import Proofs.McShiftX86_64Timed
namespace Libp2p.McShift.X86_64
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


theorem eventEq {x y : Cpu} (b : Word) (d : McDropTail.Request)
    (a : x.regs.rdi = y.regs.rdi) (k : x.regs.rsi = y.regs.rsi) (h : x.regs.rsp = y.regs.rsp) :
    McDropTail.X86_64.events b x d = McDropTail.X86_64.events b y d := by
  simp only [McDropTail.X86_64.events,McDropTail.X86_64.emptyTrace,McDropTail.X86_64.firstTrace,
    McDropTail.X86_64.middleTrace,McDropTail.X86_64.lastTrace,McDropTail.X86_64.freeTrace,
    McDropTail.X86_64.delTrace,McDropTail.X86_64.slot,McDropTail.X86_64.frame,
    McDropTail.X86_64.ptr,McDropTail.X86_64.arg,a,k,h]

theorem sameEvents (b : Word) (h : Packed s t) (sp : t.regs.rsp = frame s)
    (d : McDropTail.Request) :
    McDropTail.X86_64.events b t d = McDropTail.X86_64.events b (nested s) d :=
  eventEq _ _ h.1 h.2 sp

theorem resume (a : Packed s t) (k : Kept s t) (sp : t.regs.rsp = frame s)
    (ram : t.mem = save b s (prepare write (arg s) q.cfg x m))
    (abi : McDropTail.X86_64.Preserved t u)
    (mem : u.mem = McDropTail.X86_64.result (b-48384) t (dropRequest q.cfg x xs)) :
    AtPC s u (b+141) (after b s q.cfg x xs m) := by
  obtain ⟨keep,pc,stack,live⟩ := abi
  refine ⟨?_,live,?_,?_,?_⟩
  · rw [pc,McDropTail.X86_64.ret,sp,ram,save,write,readStored]
  · unfold Kept at k ⊢
    unfold McDropTail.X86_64.Kept at keep
    obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := k
    simpa only [k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10] using keep
  · rw [stack,sp,slotEq]
  · have spill : McDropTail.X86_64.spill (b-48384) t = free b s := by
      funext a'
      simp only [free,McDropTail.X86_64.spill,McDropTail.X86_64.slot,McDropTail.X86_64.frame,
        McDropTail.X86_64.ptr,McDropTail.X86_64.arg,sp,a.1,a.2,nested]
    rw [mem,McDropTail.X86_64.result,spill,ram]
    simp only [after,evict,del,McDropTail.X86_64.slot,McDropTail.X86_64.frame,
      McDropTail.X86_64.ptr,McDropTail.X86_64.writeWord,a.1,sp,nested,write]
    rfl

theorem execute (e : Boundary r b s q) (v : ValidRows q.cfg xs)
    (data : RowsAt r b s q.cfg xs m) (st : Saved s q m) (h : AtPC s t (b+8) m) :
    ∃ u, Loop r b s q.cfg xs t u ∧ Preserved s u ∧ u.regs.rax = 0 ∧
      u.mem = finish b s q.cfg xs m ∧ Saved s q u.mem ∧
      (schedule b s q.cfg xs).length ≤ 10 + (1000 + 1000*(2*q.cfg.capacity))*xs.length := by
  induction xs generalizing t m with
  | nil =>
    change read m (count s) = 0 at data
    obtain ⟨w,run,hw,_⟩ := counted e h st data
    rw [if_pos rfl] at hw
    obtain ⟨u,last,abi,value,mem⟩ := restore e hw st
    exact ⟨u,by rw [Loop]; exact ⟨w,run,last⟩,abi,value,mem,mem.symm ▸ st,by simp [schedule,inspectCount,epilogue]⟩
  | cons x xs ih =>
    rw [ValidRows] at v
    rw [RowsAt] at data
    obtain ⟨valid,rest⟩ := v
    obtain ⟨num,fields,stamp,readable,nested⟩ := data
    have nz : word (xs.length+1) ≠ 0 := by
      have used : xs.length + 1 ≤ q.cfg.capacity := valid.used
      have upper := valid.upper
      unfold McArgs.maxCapacity at upper
      unfold word
      bv_omega
    obtain ⟨a,first,ha,params,reg⟩ := counted e h st num
    rw [if_neg nz] at ha
    obtain ⟨w,clock,hw,args⟩ := timed e ha st params valid reg fields stamp readable
    simp only [Loop,finish,reference]
    by_cases expiredNow : expired q.cfg x = true
    · rw [if_pos expiredNow] at hw
      obtain ⟨payload,pr,layout,next⟩ := nested expiredNow
      obtain ⟨z0,send,ip,live,k,sp,ram,ax⟩ := called e hw st args payload pr
      obtain ⟨entry,incl⟩ := layout z0 ip live sp ax.1 ax.2 ram
      obtain ⟨y,drop,abi,_,mem,foot⟩ := McDropTail.X86_64.verified entry
      have hy := resume (q:=q) ax k sp ram abi mem
      have st' : Saved s q y.mem := by
        have stable : Stable (edits s q) z0.mem y.mem := widen foot incl
        rw [ram] at stable
        exact thenWrite (going st x b) stable
      rw [hy.2.2.2.2] at st'
      obtain ⟨z,back,hz⟩ := again e hy st'
      obtain ⟨u,run,p,val,out,safe,bd⟩ := ih (rest expiredNow) next st' hz
      have entryTrace := sameEvents (b-48384) ax sp (dropRequest q.cfg x xs)
      simp only [if_pos expiredNow]
      refine ⟨u,⟨a,w,first,clock,z0,y,z,send,drop,entryTrace,back,run⟩,p,val,out,safe,?_⟩
      have limit := McDropTail.X86_64.bound entry
      have slots : (dropRequest q.cfg x xs).del.slots = 2*q.cfg.capacity := entry.valid.slots
      rw [entryTrace,slots] at limit
      simp only [schedule,if_pos expiredNow,inspectCount,inspectTime,invoke,List.length_append,
        List.length_cons,List.length_nil,Nat.mul_succ]
      omega
    · rw [if_neg expiredNow] at hw
      obtain ⟨u,last,abi,value,mem⟩ := restore e hw st
      simp only [if_neg expiredNow]
      refine ⟨u,⟨a,w,first,clock,last⟩,abi,value,mem,mem.symm ▸ st,?_⟩
      simp only [schedule,if_neg expiredNow,inspectCount,inspectTime,epilogue,List.length_append,
        List.length_cons,List.length_nil,Nat.mul_succ]
      omega

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = 0 ∧ t.mem = result b s q ∧ Footprint s t q := by
  obtain ⟨a,first,h⟩ := beginHeader e
  obtain ⟨t,loop,abi,status,mem,st,_⟩ := execute e e.valid.rows e.rows (unchanged _ _) h
  exact ⟨t,⟨a,first,loop⟩,abi,status,mem,full st⟩


end Libp2p.McShift.X86_64
