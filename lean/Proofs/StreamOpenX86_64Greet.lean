import Proofs.StreamOpenX86_64PathConfigure
import Proofs.StreamOpenX86_64PathSend
import Proofs.StreamOpenX86_64PathCheckHeader
import Proofs.StreamOpenX86_64Dispose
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



def configured (b : Word) (s : Cpu) (q : Request) :=
  write (selected b s q) (ptr s+slot q+24) 3

theorem storedSlot (e : Boundary r b s q) (keep : Stable (edits s q) m n) :
    read n (frame s+64) = read m (frame s+64) :=
  keep.read (fun _ g => separateEdits e (sub 64 (by decide) g))

theorem greetingReady (e : Boundary r b s q) (nz : slot q ≠ 0)
    (st : Stable (Rest s q) (saved s) (allocated b s q)) :
    Stable (Rest s q) (saved s) (configured b s q) ∧
    Stable (Rest s q) (saved s) (greetMem b s q) ∧
    read (greetMem b s q) (frame s+64) = slot q := by
  have a0 : Stable (Rest s q) (saved s) (selected b s q) := packet st (slot q) 0 (by decide)
  have c0 := self (edits s q) (selected b s q)
  have a1 := rowWrite e.valid nz a0 3 24 (by decide)
  have c1 := wrote c0 (p:=ptr s+slot q+24) (v:=3)
    (fun _ h => .inl (slotWithin (s:=s) e.valid nz 24 (by decide) h))
  have a2 := rowWrite e.valid nz a1 q.target 352 (by decide)
  have c2 := wrote c1 (p:=ptr s+slot q+352) (v:=q.target)
    (fun _ h => .inl (slotWithin (s:=s) e.valid nz 352 (by decide) h))
  have a3 := rowWrite e.valid nz a2 q.tag 48 (by decide)
  have c3 := wrote c2 (p:=ptr s+slot q+48) (v:=q.tag)
    (fun _ h => .inl (slotWithin (s:=s) e.valid nz 48 (by decide) h))
  have a4 := rowWrite e.valid nz a3 q.list 288 (by decide)
  have c4 := wrote c3 (p:=ptr s+slot q+288) (v:=q.list)
    (fun _ h => .inl (slotWithin (s:=s) e.valid nz 288 (by decide) h))
  have a5 := rowWrite e.valid nz a4 q.count 296 (by decide)
  have c5 := wrote c4 (p:=ptr s+slot q+296) (v:=q.count)
    (fun _ h => .inl (slotWithin (s:=s) e.valid nz 296 (by decide) h))
  refine ⟨a1,packet a5 19 8 (by decide),?_⟩
  exact (readLater (a:=frame s) (m:=configure write (ptr s) q (selected b s q)) 64 72
    (by decide) (by decide) 19).trans ((storedSlot e c5).trans (stored _ _ _))

theorem linkKeeps (s : Cpu) (m : Mem) (back : Val) :
    read (write m (link s) back) (frame s+64) = read m (frame s+64) := by
  have w := wrote (self (Region (link s) 8) m) (p:=link s) (v:=back) (fun _ h => h)
  apply w.read
  rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩
  unfold link at eq; bv_omega

theorem greet (e : Boundary r b s q) (nz : slot q ≠ 0) (d : Live s t (b+139))
    (mem : t.mem = allocated b s q) (st : Stable (Rest s q) (saved s) (allocated b s q))
    (id : t.regs.rcx = slot q) :
    ∃ x, Chain r b s q t x [.code configurePath,.code sendPath,.greet,.code checkHeaderPath] ∧
      Live s x (if StreamMsOut.status (hello q) ≠ 0 then (b+273) else (b+243)) ∧
      x.mem = offerMem b s q ∧ Stable (Rest s q) (saved s) x.mem ∧
      read x.mem (frame s+64) = slot q ∧ StreamMsOut.Correct (hello q) := by
  obtain ⟨conf,gr,key⟩ := greetingReady e nz st
  obtain ⟨u,prep,h,m,ptrU,row,argU⟩ := stepConfigure e d mem st nz id
  change u.mem = configured b s q at m
  obtain ⟨v,part,pc,running,sp,held,memory,p0,p1,p2⟩ := stepSend e h m conf nz ptrU row argU
  have passed : v.mem = (write (greetMem b s q) (link s) (b+238)) := memory
  have back : ret v = (b+238) := by
    unfold ret
    rw [sp,passed]
    exact stored _ _ _
  have args : greetArgs b s v q := ⟨⟨pc,running,sp,back,p0,p1,passed,held.2.2.2.2.2.2.2.2.2.1⟩,p2⟩
  obtain ⟨w,run,l,safe,ok,eq,right,delta⟩ := afterGreet e nz args held gr
  obtain ⟨x,branch,d2,m2⟩ := stepCheckHeader e l rfl safe ok
  refine ⟨x,⟨u,prep,v,part,w,run,x,branch,rfl⟩,d2,m2.trans eq,m2.symm ▸ safe,?_,right⟩
  rw [m2,storedSlot e delta,linkKeeps]
  exact key

end Libp2p.StreamOpen.X86_64
