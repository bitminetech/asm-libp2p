import Proofs.OnAcceptedARM64Undo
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




theorem freeResult (args : UndoArgs b s u q) :
    ConnFree.ARM64.result u q.release = release b s q (configured b s q) := by
  have p := args.state

  change ConnFree.ARM64.ptr u = ptr s at p
  unfold ConnFree.ARM64.result ConnFree.ARM64.spills ConnFree.ARM64.frame
  rw [args.mem,args.sp,args.fp,args.ret,p]
  rfl

theorem releaseSlot (e : CallBoundary b s q) (fail : drop q)
    (d : Live s t (b+216)) (mem : t.mem = configured b s q)
    (h : Stable (Rest s q) (ins s) (configured b s q)) (state : ptr t = ptr s) :
    ∃ x v, Part b s q undoPath t x ∧ Piece b s q x v .free ∧
      Live s v (b+224) ∧ v.mem = release b s q (configured b s q) ∧
      Stable (Rest s q) (ins s) v.mem := by

  obtain ⟨x,part,l,m,p,y,k⟩ := freeCall e d mem h state
  have atCall : UndoArgs b s x q := ⟨l.pc,l.running,l.sp,k,p,y,l.fp,m⟩
  have ent := e.releaseEntry fail x atCall
  obtain ⟨v,freed,abi,_,done,foot,_⟩ := ConnFree.ARM64.verified ent
  refine ⟨x,v,part,⟨fail,atCall,ent,freed⟩,?_,done.trans (freeResult atCall),?_⟩

  · exact ⟨abi.1.trans atCall.ret,(congrArg State.status abi.2.1).trans l.running,
      (congrArg State.sp abi.2.1).trans l.sp,(abi.2.2 29 (by decide)).trans l.fp,
      abi.2.1.trans l.env,fun j hi a b c => (abi.2.2 j hi).trans (l.regs j hi a b c)⟩
  · have st := thenWrite (widen (ConnFree.ARM64.savedOk x q.release) (ConnFree.ARM64.withinAll ent.valid))
      (widen (ConnFree.ARM64.finalChanges ent) (Q := ConnFree.ARM64.owned x q.release) (fun _ h => .inr h))
    rw [← done,m] at st
    refine thenWrite h (widen st ?_)
    intro a g
    change Contains (x.sp-32) 32 a ∨ Contains (ptr x) q.release.heap.extent a at g
    rw [l.sp,p,e.valid.extent fail] at g
    rcases g with ⟨⟨i,hi⟩,rfl⟩|g
    · exact .inr (.inl ⟨⟨48+i,by omega⟩,by rw [BitVec.ofNat_add]; bv_omega⟩)
    · exact .inr (.inr (.inl g))

end Libp2p.OnAccepted.ARM64
