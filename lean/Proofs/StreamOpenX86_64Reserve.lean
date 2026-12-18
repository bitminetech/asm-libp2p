import Proofs.StreamOpenReadSlot
import Proofs.StreamOpenX86_64PathMux
import Proofs.StreamOpenX86_64PathYamux
import Proofs.StreamOpenX86_64PathBump
import Proofs.StreamOpenX86_64PathAllocate
import Proofs.StreamOpenX86_64PathInspect
import Proofs.StreamOpenX86_64Start
import Proofs.HeapAllocX86_64Memory
import Proofs.StreamOpenX86_64Resume
namespace Libp2p.StreamOpen.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)



theorem join {x y : List Block} (h : Chain r b s q t u x) {v : Cpu}
    (g : Chain r b s q u v y) : Chain r b s q t v (x ++ y) := by
  induction x generalizing t with
  | nil => change t = u at h; subst t; exact g
  | cons k ks ih =>
    obtain ⟨a,p,tail⟩ := h
    exact ⟨a,p,ih tail⟩

def Done (b : Word) (s t : Cpu) (q : Request) :=
  Preserved s t ∧ t.regs.rax = 0 ∧ t.mem = result b s q ∧ Footprint s t q

theorem packet (st : Stable (Rest s q) (saved s) m) (v : Word)
    (j : Nat) (hj : j+8 ≤ 168) :
    Stable (Rest s q) (saved s) (write m (frame s+word (64+j)) v) := by
  apply wrote st
  intro x h
  apply Or.inl
  rw [show frame s+word (64+j) = frame s+64+word j by
    simp [word,BitVec.ofNat_add,BitVec.add_assoc]] at h
  exact sub j hj h

theorem rowWrite (v : Valid q) (nz : slot q ≠ 0) (st : Stable (Rest s q) (saved s) m)
    (x : Word) (j : Nat) (hj : j+8 ≤ 368) :
    Stable (Rest s q) (saved s) (write m (ptr s+slot q+word j) x) :=
  wrote st (fun _ h => .inr (.inr (.inl (slotWithin (s:=s) v nz j hj h))))

def leading (q : Request) : List Block :=
  [.code savePath] ++
  (if quic q then [] else [.code muxPath] ++ (if yamux q then [.code yamuxPath] else []) ++ [.code bumpPath])

def reserved (s : Cpu) (q : Request) := reserve write (ptr s) q (initial s q)

theorem prep (e : Boundary r b s q) :
    ∃ t, Chain r b s q s t (leading q) ∧ Live s t (b+93) ∧
      t.mem = reserved s q ∧ ptr t = ptr s ∧ t.regs.r9 = wire q := by
  obtain ⟨u,g,d,mem,p,owner,flags,zero⟩ := start e
  unfold leading reserved reserve wire
  by_cases qu : quic q
  · rw [if_pos qu] at d
    rw [if_pos qu,if_pos qu,if_pos qu]
    exact ⟨u,⟨u,g,rfl⟩,d,mem,p,zero⟩
  rw [if_neg qu] at d
  rw [if_neg qu,if_neg qu,if_neg qu]
  have h := initRest s q
  obtain ⟨v,a,l,m,p1,o,n,num⟩ := stepMux e d mem h qu p owner flags
  by_cases y : yamux q
  · rw [if_pos y] at l ⊢
    obtain ⟨w,c,l1,m1,p2,o2,n2,two⟩ := stepYamux e l m h p1 o n
    obtain ⟨x,f,live,m2,st,id⟩ := stepBump e l1 m1 h p2 o2 n2 (by rw [if_pos y]; exact two)
    exact ⟨x,⟨u,g,v,a,w,c,x,f,rfl⟩,live,m2,st,id⟩
  · rw [if_neg y] at l ⊢
    obtain ⟨x,f,live,m2,st,id⟩ := stepBump e l m h p1 o n (by rw [if_neg y]; exact num)
    exact ⟨x,⟨u,g,v,a,x,f,rfl⟩,live,m2,st,id⟩

theorem reserveRest (s : Cpu) (v : Valid q) : Stable (Rest s q) (saved s) (reserved s q) := by
  unfold reserved reserve
  split
  · exact initRest s q
  · exact wrote (initRest s q) (fun _ h => .inr (.inr (.inl (connWithin (s:=s) v 1488 (by decide) h))))

theorem allocRest (b : Word) (s : Cpu) (v : Valid q) : Stable (Rest s q) (saved s) (allocMem b s q) :=
  packet (packet (reserveRest s v) (wire q) 8 (by decide)) 1 16 (by decide)

theorem slotRead (e : Boundary r b s q) :
    read (allocated b s q) (frame s+88) = slot q := by
  unfold allocated StreamNew.X86_64.result
  apply readSlot write read e.valid (ptr s) (frame s+88) _
    (fun m => stored m _)
  intro m x j _ hj
  have step : Stable (Region (ptr s) q.extent) m (write m (ptr s+word j) x) :=
    wrote (self _ _) (fun _ h => sub j hj h)
  exact step.read (fun _ h u => e.stackApart _ (.inl (sub 88 (by decide) h)) u)

def prefixRoute (q : Request) : List Block :=
  leading q ++ [.code allocatePath,.alloc,.code inspectPath]

theorem allocateSlot (e : Boundary r b s q) :
    ∃ x, Chain r b s q s x (prefixRoute q) ∧
      Live s x (if slot q = 0 then (b+536) else (b+139)) ∧
      x.mem = allocated b s q ∧ Stable (Rest s q) (saved s) (allocated b s q) ∧
      x.regs.rcx = slot q ∧ StreamNew.Outcome (create q) := by
  obtain ⟨u,lead,d,mem,p,num⟩ := prep e
  obtain ⟨v,part,pc,running,sp,held,memory,p0,p1,p2⟩ := stepAllocate e d mem (reserveRest s e.valid) p num
  have passed : v.mem = (write (allocMem b s q) (link s) (b+125)) := memory
  have back : ret v = (b+125) := by
    unfold ret
    rw [sp,passed]
    exact stored _ _ _
  have args : allocArgs b s v q := ⟨⟨pc,running,sp,back,p0,p1,passed,held.2.2.2.2.2.2.2.2.2.1⟩,p2⟩
  obtain ⟨w,alloc,live,st,_,eq,outcome⟩ := afterAlloc e args held (allocRest b s e.valid)
  rw [eq] at st
  obtain ⟨x,read,h,m,k⟩ := stepInspect e live eq st (slotRead e)
  refine ⟨x,?_,h,m,st,k,outcome⟩
  unfold prefixRoute
  exact join lead ⟨v,part,w,alloc,x,read,rfl⟩

end Libp2p.StreamOpen.X86_64
