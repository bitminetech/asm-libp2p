import Proofs.HeapAllocX86_64Start
import Proofs.OnAcceptedX86_64Start
namespace Libp2p.OnAccepted.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)




private theorem matchResult (cfg : ConnNew.Request)
    (m : u.mem = t.mem) (stack : u.regs.rsp = t.regs.rsp)
    (p : ConnNew.X86_64.ptr u = ConnNew.X86_64.ptr t) (r0 : ConnNew.X86_64.arg u = ConnNew.X86_64.arg t)
    (dest : ConnNew.X86_64.out u = ConnNew.X86_64.out t)  :
    ConnNew.X86_64.result (b+13488) u cfg = ConnNew.X86_64.result (b+13488) t cfg := by
  have aux : ConnNew.X86_64.buffer (b+13488) u cfg = ConnNew.X86_64.buffer (b+13488) t cfg := by
    funext n
    simp only [ConnNew.X86_64.buffer,ConnNew.X86_64.frame,ConnNew.X86_64.link,stack,p]
  have aux2 : ConnNew.X86_64.reserve (b+13488) u cfg = ConnNew.X86_64.reserve (b+13488) t cfg := by
    funext n
    simp only [ConnNew.X86_64.reserve,ConnNew.X86_64.link,ConnNew.X86_64.frame,stack,p,dest]
  simp only [aux,aux2,ConnNew.X86_64.result,ConnNew.X86_64.reserve,ConnNew.X86_64.buffer,ConnNew.X86_64.prepared,
    ConnNew.X86_64.fields,ConnNew.X86_64.saved,ConnNew.X86_64.pair,ConnNew.X86_64.frame,
    ConnNew.X86_64.link, ConnNew.X86_64.frame,p,r0,dest,m,stack]

theorem linked (args : NewArgs b s u q) :
    ConnNew.X86_64.result (b+13488) u q.allocation = allocated b s q := by
  obtain ⟨x,o⟩ := args
  exact matchResult (u:=u) (t:=called b s q) (b:=b) q.allocation
    x.mem x.sp x.state x.input o

def Core (s : Cpu) (q : Request) (a : Val) :=
  Region (link s) 8 a ∨ Region (frame s+24) 48 a ∨
  Region (link s-80) 80 a ∨ Region (ptr s) q.allocation.heap.extent a

theorem coreWrites (s : Cpu) (q : Request) :
    Stable (Core s q) (ins s) (write (prepared s q) (link s) (b+50)) :=
  weaken (wrote (preparedStack s q) (p:=link s) (v:=b+50) (fun _ h => .inl h))
    (by rintro a (h|h); exact .inl h; exact .inr (.inl h))

theorem coreChanges (e : ConnNew.X86_64.Boundary r (b+13488) u q.allocation) (args : NewArgs b s u q) :
    Stable (Core s q) (ins s) (allocated b s q) := by
  rw [← linked args]

  obtain ⟨t,_,_,_,done,foot⟩ := ConnNew.X86_64.verified e
  unfold ConnNew.X86_64.Footprint at foot
  rw [done,args.1.mem] at foot
  apply chain (coreWrites s q)
  apply weaken (P:=ConnNew.X86_64.owned u q.allocation) foot
  intro a h
  change (Region (u.regs.rsp-72) 72 a ∨ Region (u.regs.rsp-72-8) 8 a) ∨
    Region (ptr u) q.allocation.heap.extent a ∨ Region (out u) 8 a at h
  rw [args.1.sp,args.1.state,args.2] at h
  rcases h with (h|h)|h|h
  · refine .inr (.inr (.inl ?_))
    obtain ⟨i,hi,rfl⟩ := h
    exact ⟨i + 8,by omega,by rw [BitVec.ofNat_add]; bv_omega⟩
  · refine .inr (.inr (.inl ?_))
    obtain ⟨i,hi,rfl⟩ := h
    exact ⟨i,by omega,by bv_omega⟩
  · exact .inr (.inr (.inr h))
  · exact .inr (.inl (innerWord s 24 (by decide) h))

theorem ready (e : Boundary r b s q) :
    ∃ v, Part r b s q startPath s v ∧ NewArgs b s v q ∧ Kept s v := by
  obtain ⟨u,h,pc,run,sp,kept,m,p,x,o⟩ := start e
  have retVal : ret u = b+50 := by
    unfold ret
    rw [m,sp]
    exact stored _ _ _
  exact ⟨u,h,⟨⟨pc,run,sp,retVal,p,x,m,kept.2.2.2.2.2.2.2.2.2.1⟩,o⟩,kept⟩

theorem observed (e : Boundary r b s q) (args : NewArgs b s u q) :
    View read (ptr s) (frame s+48) q.allocation (allocated b s q) (word (OnAccepted.start q)) := by
  have observed := view (e.allocateEntry u args) e.valid.inbound
  have first := args.1.state
  have last := args.2
  change View read (ptr u) (out u) q.allocation (ConnNew.X86_64.result (b+13488) u q.allocation) (read u.mem (ptr u+1296)) at observed
  rw [linked args,first,last,args.1.mem] at observed
  rw [← e.table]
  have fixed : read (write (prepared s q) (link s) (b+50)) (ptr s+1296) = read s.mem (ptr s+1296) := by
    have size := e.valid.allocation.heap.start
    have extent : 1296+8 ≤ q.allocation.heap.extent := by unfold HeapAlloc.Request.extent; omega

    have tmp := scratchWrites (wrote (preparedStack s q) (p:=link s) (v:=b+50) (fun _ h => .inl h))
    exact tmp.read (fun _ h w => e.stackApart _ w (sub 1296 extent h))

  rw [fixed] at observed
  exact observed

end Libp2p.OnAccepted.X86_64
