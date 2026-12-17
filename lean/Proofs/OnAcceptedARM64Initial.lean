import Proofs.OnAcceptedARM64Allocate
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



def quiet (s : State) (q : Request) (a : Word) :=
  scratch s a ∨ Contains (ptr s) q.allocation.heap.extent a

theorem extend (h : Stable (Core s q) (ins s) m) : Stable (Rest s q) (ins s) m := by
  apply widen h
  rintro a (h|h|h)
  · exact .inl h
  · exact .inr (.inl h)

  · exact .inr (.inr (.inl h))

theorem quietWrite (h : Stable (Core s q) (ins s) m) : Stable (quiet s q) s.mem m := by
  apply thenWrite (widen (insAll s) (fun _ a => .inl (.inl a)))
  apply widen h
  rintro a (x|x|x)
  · exact .inl (.inl (subrange 40 (by decide) x))
  · exact .inl (.inr x)
  · exact .inr x

theorem actionRead (e : CallBoundary b s q) (h : Stable (Core s q) (ins s) m)
    (i : Nat) (hi : i+8 ≤ q.size) : Memory.read64 m (out s+word i) = Memory.read64 s.mem (out s+word i) := by
  apply (quietWrite h).read64
  exact fun j hj d => e.actionApart _ d (subrange i hi ⟨⟨j,hj⟩,rfl⟩)

theorem eventRead (e : CallBoundary b s q) (h : Stable (Rest s q) (ins s) m)
    (i : Nat) (hi : i+8 ≤ 56) : Memory.read64 m (arg s+word i) = Memory.read64 s.mem (arg s+word i) := by
  apply (allChanges h).read64
  exact fun j hj d => (e.separate _ d).2.1 (subrange i hi ⟨⟨j,hj⟩,rfl⟩)

theorem allocate (e : CallBoundary b s q) :
    ∃ x t, Part b s q startPath s x ∧ Piece b s q x t .allocate ∧
      Live s t (b+36) ∧ t.mem = allocated b s q ∧
      Stable (Core s q) (ins s) (allocated b s q) ∧
      View Memory.read64 (ptr s) (frame s+56) q.allocation (allocated b s q) (word (OnAccepted.start q)) := by
  obtain ⟨x,init,args,d⟩ := ready e
  have ent := e.allocateEntry x args
  obtain ⟨t,run,abi,_,mem,_⟩ := ConnNew.ARM64.verified ent
  refine ⟨x,t,init,⟨args,ent,run⟩,?_,mem.trans (linked args),coreChanges ent args,observed e args⟩

  exact ⟨abi.1.trans args.1.ret,(congrArg State.status abi.2.1).trans d.running,
    (congrArg State.sp abi.2.1).trans d.sp,(abi.2.2 29 (by decide)).trans d.fp,
    abi.2.1.trans d.env,fun j h a b c => (abi.2.2 j h).trans (d.regs j h a b c)⟩

end Libp2p.OnAccepted.ARM64
