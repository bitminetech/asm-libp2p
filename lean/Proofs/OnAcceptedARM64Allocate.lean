import Proofs.OnAcceptedARM64Start
namespace Libp2p.OnAccepted.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)



private theorem matchResult (cfg : ConnNew.Request)
    (m : u.mem = t.mem) (stack : u.sp = t.sp)
    (p : ConnNew.ARM64.ptr u = ConnNew.ARM64.ptr t) (r0 : ConnNew.ARM64.arg u = ConnNew.ARM64.arg t)
    (dest : ConnNew.ARM64.out u = ConnNew.ARM64.out t) (fp : u.readReg64 .x29 = t.readReg64 .x29) (lr : u.readReg64 .lr = t.readReg64 .lr) :
    ConnNew.ARM64.result u cfg = ConnNew.ARM64.result t cfg := by
  have aux : ConnNew.ARM64.buffer u cfg = ConnNew.ARM64.buffer t cfg := by
    funext n
    simp only [ConnNew.ARM64.buffer,ConnNew.ARM64.frame,stack,p]
  simp only [aux,ConnNew.ARM64.result,ConnNew.ARM64.reserve,ConnNew.ARM64.buffer,ConnNew.ARM64.prepared,
    ConnNew.ARM64.fields,ConnNew.ARM64.saved,ConnNew.ARM64.pair,ConnNew.ARM64.frame,
    ConnNew.ARM64.inputs, ConnNew.ARM64.frame,p,r0,dest,m,stack,fp,lr]

theorem linked (args : NewArgs b s u q) :
    ConnNew.ARM64.result u q.allocation = allocated b s q := by
  obtain ⟨x,o⟩ := args
  exact matchResult (u:=u) (t:=called b s q) q.allocation
    x.mem x.sp x.state x.input o x.fp x.ret

def Core (s : State) (q : Request) (a : Word) :=
  Contains (frame s+40) 40 a ∨ Contains (frame s-80) 80 a ∨ Contains (ptr s) q.allocation.heap.extent a


theorem coreWrites (s : State) (q : Request) : Stable (Core s q) (ins s) (prepared s q) :=
  ((Stable.refl _ _).word (fun _ h => .inl (innerWord s 0 (by decide) h))).word
    (fun _ h => .inl (innerWord s 8 (by decide) h))

theorem coreChanges (e : ConnNew.ARM64.CallBoundary (b+12368) u q.allocation) (args : NewArgs b s u q) :
    Stable (Core s q) (ins s) (allocated b s q) := by
  rw [← linked args]

  obtain ⟨x,_,d,mem⟩ := ConnNew.ARM64.lookup e
  obtain ⟨y,_,live,eq,inputs⟩ := ConnNew.ARM64.selectSlot e d mem
  obtain ⟨_,_,_,_,_,done,delta⟩ := ConnNew.ARM64.finish e live eq inputs
  have ch := ConnNew.ARM64.allChanges delta
  rw [done,args.1.mem] at ch
  apply thenWrite (coreWrites s q)
  refine widen ch ?_
  intro a h
  change Contains (u.sp-80) 80 a ∨ Contains (ptr u) q.allocation.heap.extent a ∨ Contains (out u) 8 a at h
  rw [args.1.sp,args.1.state,args.2] at h
  rcases h with h|h|h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · exact .inl (innerWord s 16 (by decide) h)

theorem ready (e : CallBoundary b s q) :
    ∃ v, Part b s q startPath s v ∧ NewArgs b s v q ∧ Live s v (b+12368) := by
  obtain ⟨u,h,d,m,p,x,l,o⟩ := start e
  exact ⟨u,h,⟨⟨d.pc,d.running,d.sp,l,p,x,d.fp,m⟩,o⟩,d⟩

theorem observed (e : CallBoundary b s q) (args : NewArgs b s u q) :
    View Memory.read64 (ptr s) (frame s+56) q.allocation (allocated b s q) (word (OnAccepted.start q)) := by
  have observed := view (e.allocateEntry u args) e.valid.inbound
  have first := args.1.state
  have last := args.2
  change View Memory.read64 (ptr u) (out u) q.allocation (ConnNew.ARM64.result u q.allocation) (Memory.read64 u.mem (ptr u+1296)) at observed
  rw [linked args,first,last,args.1.mem] at observed
  rw [← e.table]
  have fixed : Memory.read64 (prepared s q) (ptr s+1296) = Memory.read64 s.mem (ptr s+1296) := by
    have size := e.valid.allocation.heap.start
    have extent : 1296+8 ≤ q.allocation.heap.extent := by unfold HeapAlloc.Request.extent; omega

    apply (preparedAll s q).read64
    exact fun j hj h => e.stackApart _ (.inl h) (subrange 1296 extent ⟨⟨j,hj⟩,rfl⟩)

  rw [fixed] at observed
  exact observed

end Libp2p.OnAccepted.ARM64
