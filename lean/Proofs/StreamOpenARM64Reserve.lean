import Proofs.StreamOpenReadSlot
import Proofs.StreamOpenARM64PathMux
import Proofs.StreamOpenARM64PathYamux
import Proofs.StreamOpenARM64PathBump
import Proofs.StreamOpenARM64PathAllocate
import Proofs.StreamOpenARM64PathInspect
import Proofs.StreamOpenARM64Start
import Proofs.StreamOpenARM64Resume
namespace Libp2p.StreamOpen.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)



theorem join {x y : List Block} (h : Chain b s q t u x) {v : State}
    (g : Chain b s q u v y) : Chain b s q t v (x ++ y) := by
  induction x generalizing t with
  | nil => change t = u at h; subst t; exact g
  | cons k ks ih =>
    obtain ⟨a,p,tail⟩ := h
    exact ⟨a,p,ih tail⟩

def Done (b : Word) (s t : State) (q : Request) :=
  Preserved s t ∧ ptr t = 0 ∧ t.mem = result b s q ∧ Footprint s t q

theorem packet (st : Stable (Rest s q) (saved s) m) (v : Word)
    (j : Nat) (hj : j+8 ≤ 160) :
    Stable (Rest s q) (saved s) (Memory.write64 m (frame s+word (48+j)) v) := by
  apply Stable.word st
  intro x h
  apply Or.inl
  rw [show frame s+word (48+j) = frame s+48+word j by
    simp [word,BitVec.ofNat_add,BitVec.add_assoc]] at h
  exact subrange j hj h

theorem rowWrite (v : Valid q) (nz : slot q ≠ 0) (st : Stable (Rest s q) (saved s) m)
    (x : Word) (j : Nat) (hj : j+8 ≤ 368) :
    Stable (Rest s q) (saved s) (Memory.write64 m (ptr s+slot q+word j) x) :=
  st.word (fun _ h => .inr (.inl (slotWithin (s:=s) v nz j hj h)))

def leading (q : Request) : List Block :=
  [.code savePath] ++
  (if quic q then [] else [.code muxPath] ++ (if yamux q then [.code yamuxPath] else []) ++ [.code bumpPath])

def reserved (s : State) (q : Request) := reserve Memory.write64 (ptr s) q (initial s q)

theorem prep (e : CallBoundary b s q) :
    ∃ t, Chain b s q s t (leading q) ∧ Live s t (b+76) ∧
      t.mem = reserved s q ∧ ptr t = ptr s ∧ t.readReg64 .x5 = wire q := by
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

theorem reserveRest (s : State) (v : Valid q) : Stable (Rest s q) (saved s) (reserved s q) := by
  unfold reserved reserve
  split
  · exact initRest s q
  · exact (initRest s q).word (fun _ h => .inr (.inl (connWithin (s:=s) v 1488 (by decide) h)))

theorem allocRest (b : Word) (s : State) (v : Valid q) : Stable (Rest s q) (saved s) (allocMem b s q) :=
  packet (packet (reserveRest s v) (wire q) 8 (by decide)) 1 16 (by decide)

theorem slotRead (e : CallBoundary b s q) :
    Memory.read64 (allocated b s q) (frame s+72) = slot q := by
  unfold allocated StreamNew.ARM64.result
  apply readSlot Memory.write64 Memory.read64 e.valid (ptr s) (frame s+72) _
    (fun m => readWordWrite m _)
  intro m x j _ hj
  have step : Stable (Contains (ptr s) q.extent) m (Memory.write64 m (ptr s+word j) x) :=
    (Stable.refl _ _).word (fun _ h => subrange j hj h)
  exact step.read64 (fun k hk u => e.stackApart _ (frameWord s 72 (by decide) ⟨⟨k,hk⟩,rfl⟩) u)

def prefixRoute (q : Request) : List Block :=
  leading q ++ [.code allocatePath,.alloc,.code inspectPath]

theorem allocateSlot (e : CallBoundary b s q) :
    ∃ x, Chain b s q s x (prefixRoute q) ∧
      Live s x (if slot q = 0 then (b+404) else (b+108)) ∧
      x.mem = allocated b s q ∧ Stable (Rest s q) (saved s) (allocated b s q) ∧
      x.readReg64 .x3 = slot q ∧ StreamNew.Outcome (create q) := by
  obtain ⟨u,lead,d,mem,p,num⟩ := prep e
  obtain ⟨v,part,held,memory,p0,p1,p2,lr⟩ := stepAllocate e d mem (reserveRest s e.valid) p num
  have passed : v.mem = (allocMem b s q) := memory
  have args : allocArgs b s v q := ⟨⟨held.pc,held.running,held.sp,lr,p0,p1,held.fp,passed⟩,p2⟩
  obtain ⟨w,alloc,live,st,_,eq,outcome⟩ := afterAlloc e args held (allocRest b s e.valid)
  rw [eq] at st
  obtain ⟨x,read,h,m,k⟩ := stepInspect e live eq st (slotRead e)
  refine ⟨x,?_,h,m,st,k,outcome⟩
  unfold prefixRoute
  exact join lead ⟨v,part,w,alloc,x,read,rfl⟩

end Libp2p.StreamOpen.ARM64
