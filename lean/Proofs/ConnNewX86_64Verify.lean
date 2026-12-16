import Proofs.ConnNewX86_64Issue
import Proofs.ConnNewX86_64Return
import Proofs.ConnNewX86_64Publish
namespace Libp2p.ConnNew.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

theorem heapTrace_eq {w : Cpu} (bp : ptr t = ptr w)
    (ba : arg t = arg w) (bo : out t = out w) (sp : t.regs.rsp = w.regs.rsp) :
    HeapAlloc.X86_64.events b t q.heap = HeapAlloc.X86_64.events b w q.heap := by
  have same : HeapAlloc.X86_64.record b t q.heap = HeapAlloc.X86_64.record b w q.heap := by
    funext x
    cases x <;> simp only [HeapAlloc.X86_64.record,HeapAlloc.X86_64.ptr,HeapAlloc.X86_64.arg,
      HeapAlloc.X86_64.out,ptr,arg,out] at bp ba bo ⊢ <;> simp only [bp,ba,bo,sp]
  rw [HeapAlloc.X86_64.events,HeapAlloc.X86_64.events,same]

theorem tcp (e : Boundary r b s q) (h : needsHeap q)
    (d : Live s t (b+99)) (mem : t.mem = checked b s q) (args : Args s t q) :
    ∃ u, HeapRun r b s q t u ∧ Live s u (if rx q = 0 then b+267 else b+183) ∧
      u.mem = pending b s q ∧ (rx q ≠ 0 → Args s u q) := by
  obtain ⟨x,pre,lx,hx⟩ := issue e d mem args
  have entry := e.heapEntry h x hx
  obtain ⟨_,_,bp,ba,bo,sp,mx⟩ := hx
  obtain ⟨y,rn,⟨kept,pc,stack,run⟩,_,my,_⟩ := HeapAlloc.X86_64.verified entry
  have ly : Live s y (b+123) := by
    refine ⟨?_,run,?_,?_⟩
    · rw [pc,HeapAlloc.X86_64.ret,mx,sp]
      exact stored _ _ _
    · rw [stack,sp,link,BitVec.sub_add_cancel]
    · unfold HeapAlloc.X86_64.Kept at kept
      unfold Kept at lx ⊢
      simp only [kept,lx,and_self]
  have result : y.mem = buffer b s q (checked b s q) := by
    rw [my,HeapAlloc.X86_64.result,mx]
    change HeapAlloc.expected write (ptr x) (out x) _ _ = _
    rw [bp,bo]
    rfl
  obtain ⟨u,last,lu,mu,au⟩ := receiveHeap e ly result h.1
  refine ⟨u,?_,lu,mu,au⟩
  rw [HeapRun,if_pos h]
  exact ⟨x,y,pre,entry,heapTrace_eq (w:=heapState s) bp ba bo sp,rn,last⟩

def Finish (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ u v, HeapRun r b s q t u ∧ (if offset q = 0 then u = v else Part r b s q publishPath u v) ∧
    Live s v (b+267) ∧ v.mem = result b s q ∧ Stable (Rest s q) (saved s) v.mem

theorem finish (e : Boundary r b s q) (d : Live s t (resume b q))
    (mem : t.mem = checked b s q) (args : slot q ≠ 0 → Args s t q) : Finish r b s t q := by
  by_cases nz : slot q = 0
  · have no : ¬needsHeap q := fun h => h.1 nz
    have z : offset q = 0 := by simp [offset,nz]
    rw [resume,if_pos nz] at d
    refine ⟨t,t,by rw [HeapRun,if_neg no],by rw [if_pos z],d,?_,?_⟩
    · rw [result,reference,if_pos nz]; exact mem
    · rw [mem]; exact slotRest e.valid b s
  rw [resume,if_neg nz] at d
  by_cases qu : quic q = 0
  · rw [if_pos qu] at d
    obtain ⟨u,r,l,m,a⟩ := tcp e ⟨nz,qu⟩ d mem (args nz)
    have eq : result b s q =
        if rx q = 0 then pending b s q else publish write (ptr s) q (pending b s q) := by
      rw [result,reference,if_neg nz,if_neg (fun h => h qu)]
      unfold pending checked
      by_cases h : rx q = 0 <;> first | rw [if_pos h,if_pos h,if_pos h] | rw [if_neg h,if_neg h,if_neg h]
    by_cases fail : rx q = 0
    · rw [if_pos fail] at eq l
      exact ⟨u,u,r,by rw [if_pos (show offset q = 0 by simp [offset,qu,fail])],
        l,m.trans eq.symm,by rw [m]; exact pendingRest e nz⟩
    rw [if_neg fail] at eq l
    have later (i : Nat) (hi : i+8 ≤ 1592) :
        read (pending b s q) (ptr s+word i) = read s.mem (ptr s+word i) := by
      simp only [pending,if_neg fail]
      exact (beforeRow e nz i hi 128 (by decide) _).trans (heapFixed e i hi)
    obtain ⟨v,pub,lv,mv,st⟩ := publishRow e l m nz (a fail) (pendingRest e nz)
      ((later 704 (by decide)).trans e.fields.handshake) ((later 1584 (by decide)).trans e.fields.live)
    exact ⟨u,v,r,by rw [if_neg (show offset q ≠ 0 by rw [offset,if_neg (fun h => fail h.2)]; exact nz)]; exact pub,lv,mv.trans eq.symm,by rw [mv]; exact st⟩
  rw [if_neg qu] at d
  have no : ¬needsHeap q := fun h => qu h.2
  obtain ⟨v,pub,lv,mv,st⟩ := publishRow e d mem nz (args nz) (slotRest e.valid b s)
    ((slotFixed e 704 (by decide)).trans e.fields.handshake)
    ((slotFixed e 1584 (by decide)).trans e.fields.live)
  refine ⟨t,v,by rw [HeapRun,if_neg no],by rw [if_neg (show offset q ≠ 0 by rw [offset,if_neg (fun h => qu h.1)]; exact nz)]; exact pub,lv,?_,by rw [mv]; exact st⟩
  rw [result,reference,if_neg nz,if_pos qu]; exact mv

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = 0 ∧ t.mem = result b s q ∧ Footprint s t q := by
  obtain ⟨x,app,d,mem⟩ := lookup e
  obtain ⟨y,sel,live,eq,args⟩ := selectSlot e d mem
  obtain ⟨u,v,heap,pub,h,done,delta⟩ := finish e live eq args
  have st := allChanges delta
  obtain ⟨t,ret,abi,z,last⟩ := restore e h st
  exact ⟨t,⟨x,y,u,v,start e,app,sel,heap,pub,ret⟩,abi,z,last.trans done,
    by unfold Footprint; rw [last]; exact st⟩



end Libp2p.ConnNew.X86_64
