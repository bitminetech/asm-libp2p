import Proofs.StreamOpenARM64PathConfigure
import Proofs.StreamOpenARM64PathSend
import Proofs.StreamOpenARM64PathCheckHeader
import Proofs.StreamOpenARM64Dispose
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



def configured (b : Word) (s : State) (q : Request) :=
  Memory.write64 (selected b s q) (ptr s+slot q+24) 3

theorem storedSlot (e : CallBoundary b s q) (keep : Stable (edits s q) m n) :
    Memory.read64 n (frame s+48) = Memory.read64 m (frame s+48) :=
  keep.read64 (fun j hj => separateEdits e (frameWord s 48 (by decide) ⟨⟨j,hj⟩,rfl⟩))

theorem greetingReady (e : CallBoundary b s q) (nz : slot q ≠ 0)
    (st : Stable (Rest s q) (saved s) (allocated b s q)) :
    Stable (Rest s q) (saved s) (configured b s q) ∧
    Stable (Rest s q) (saved s) (greetMem b s q) ∧
    Memory.read64 (greetMem b s q) (frame s+48) = slot q := by
  have a0 : Stable (Rest s q) (saved s) (selected b s q) := packet st (slot q) 0 (by decide)
  have c0 := Stable.refl (edits s q) (selected b s q)
  have a1 := rowWrite e.valid nz a0 3 24 (by decide)
  have c1 := c0.word (p:=ptr s+slot q+24) (v:=3)
    (fun _ h => .inl (slotWithin (s:=s) e.valid nz 24 (by decide) h))
  have a2 := rowWrite e.valid nz a1 q.target 352 (by decide)
  have c2 := c1.word (p:=ptr s+slot q+352) (v:=q.target)
    (fun _ h => .inl (slotWithin (s:=s) e.valid nz 352 (by decide) h))
  have a3 := rowWrite e.valid nz a2 q.tag 48 (by decide)
  have c3 := c2.word (p:=ptr s+slot q+48) (v:=q.tag)
    (fun _ h => .inl (slotWithin (s:=s) e.valid nz 48 (by decide) h))
  have a4 := rowWrite e.valid nz a3 q.list 288 (by decide)
  have c4 := c3.word (p:=ptr s+slot q+288) (v:=q.list)
    (fun _ h => .inl (slotWithin (s:=s) e.valid nz 288 (by decide) h))
  have a5 := rowWrite e.valid nz a4 q.count 296 (by decide)
  have c5 := c4.word (p:=ptr s+slot q+296) (v:=q.count)
    (fun _ h => .inl (slotWithin (s:=s) e.valid nz 296 (by decide) h))
  refine ⟨a1,packet a5 19 8 (by decide),?_⟩
  exact (readLater (a:=frame s) (m:=configure Memory.write64 (ptr s) q (selected b s q)) 48 56
    (by decide) (by decide) 19).trans ((storedSlot e c5).trans (readWordWrite _ _ _))

theorem greet (e : CallBoundary b s q) (nz : slot q ≠ 0) (d : Live s t (b+108))
    (mem : t.mem = allocated b s q) (st : Stable (Rest s q) (saved s) (allocated b s q))
    (id : t.readReg64 .x3 = slot q) :
    ∃ x, Chain b s q t x [.code configurePath,.code sendPath,.greet,.code checkHeaderPath] ∧
      Live s x (if StreamMsOut.status (hello q) ≠ 0 then (b+212) else (b+188)) ∧
      x.mem = offerMem b s q ∧ Stable (Rest s q) (saved s) x.mem ∧
      Memory.read64 x.mem (frame s+48) = slot q ∧ StreamMsOut.Correct (hello q) := by
  obtain ⟨conf,gr,key⟩ := greetingReady e nz st
  obtain ⟨u,prep,h,m,ptrU,row,argU⟩ := stepConfigure e d mem st nz id
  change u.mem = configured b s q at m
  obtain ⟨v,part,held,memory,p0,p1,p2,lr⟩ := stepSend e h m conf nz ptrU row argU
  have passed : v.mem = (greetMem b s q) := memory
  have args : greetArgs b s v q := ⟨⟨held.pc,held.running,held.sp,lr,p0,p1,held.fp,passed⟩,p2⟩
  obtain ⟨w,run,l,safe,ok,eq,right,delta⟩ := afterGreet e nz args held gr
  obtain ⟨x,branch,d2,m2⟩ := stepCheckHeader e l rfl safe ok
  refine ⟨x,⟨u,prep,v,part,w,run,x,branch,rfl⟩,d2,m2.trans eq,m2.symm ▸ safe,?_,right⟩
  rw [m2,storedSlot e delta]
  exact key

end Libp2p.StreamOpen.ARM64
