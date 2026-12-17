import Proofs.StreamFreeARM64Work
namespace Libp2p.StreamFree.ARM64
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

theorem resetReturn (e : CallBoundary b s q) :
    ∃ x v, Part b s q startPath s x ∧ Piece b s q x v .reset ∧
      Live s v (b+20) ∧ v.mem = queued b s q := by
  obtain ⟨x,part,l,m,p,y,k⟩ := start e
  have atCall : QueueArgs b s x q := ⟨l.pc,l.running,l.sp,k,p,y,l.fp,m⟩
  have ent := e.resetEntry x atCall
  obtain ⟨v,ran,abi,_,done,_⟩ := StreamReset.ARM64.verified ent
  refine ⟨x,v,part,⟨atCall,ent,ran⟩,?_,?_⟩
  · exact ⟨abi.1.trans k,(congrArg State.status abi.2.1).trans l.running,
      (congrArg State.sp abi.2.1).trans l.sp,(abi.2.2 29 (by decide)).trans l.fp,
      abi.2.1.trans l.env,fun j hi a b c => (abi.2.2 j hi).trans (l.regs j hi a b c)⟩
  · refine done.trans ?_
    unfold StreamReset.ARM64.result StreamReset.ARM64.spills StreamReset.ARM64.initialFrame StreamReset.ARM64.marshal StreamReset.ARM64.frame
    change StreamReset.ARM64.ptr x = _ at p
    rw [p,m,l.sp,l.fp,k]
    rfl

theorem rpcReturn (e : CallBoundary b s q) (d : Live s t (b+20)) (mem : t.mem = queued b s q) :
    ∃ x v, Part b s q rpcPath t x ∧ Piece b s q x v .rpc ∧
      Live s v (b+36) ∧ v.mem = freed b s q := by
  obtain ⟨x,part,l,m,p,y,k⟩ := rpcCall e d mem (afterQueue e)
  have atCall : RpcArgs b s x q := ⟨l.pc,l.running,l.sp,k,p,y,l.fp,m⟩
  have ent := e.rpcEntry x atCall
  obtain ⟨v,ran,abi,_,done,_⟩ := HeapFree.ARM64.verified ent
  refine ⟨x,v,part,⟨atCall,ent,ran⟩,?_,?_⟩
  · exact ⟨abi.1.trans k,(congrArg State.status abi.2.1).trans l.running,
      (congrArg State.sp abi.2.1).trans l.sp,(abi.2.2 29 (by decide)).trans l.fp,
      abi.2.1.trans l.env,fun j hi a b c => (abi.2.2 j hi).trans (l.regs j hi a b c)⟩
  · refine done.trans ?_
    unfold HeapFree.ARM64.result
    change HeapFree.ARM64.ptr x = _ at p
    rw [p,m]
    rfl

theorem proposalsReturn (e : CallBoundary b s q) (d : Live s t (b+36)) (mem : t.mem = freed b s q) :
    ∃ x v, Part b s q propsPath t x ∧ Piece b s q x v .proposals ∧
      Live s v (b+52) ∧ v.mem = released b s q := by
  obtain ⟨x,part,l,m,p,y,k⟩ := propsCall e d mem (afterRpc e)
  have atCall : ProposalsArgs b s x q := ⟨l.pc,l.running,l.sp,k,p,y,l.fp,m⟩
  have ent := e.proposalsEntry x atCall
  obtain ⟨v,ran,abi,_,done,_⟩ := HeapFree.ARM64.verified ent
  refine ⟨x,v,part,⟨atCall,ent,ran⟩,?_,?_⟩
  · exact ⟨abi.1.trans k,(congrArg State.status abi.2.1).trans l.running,
      (congrArg State.sp abi.2.1).trans l.sp,(abi.2.2 29 (by decide)).trans l.fp,
      abi.2.1.trans l.env,fun j hi a b c => (abi.2.2 j hi).trans (l.regs j hi a b c)⟩
  · refine done.trans ?_
    unfold HeapFree.ARM64.result
    change HeapFree.ARM64.ptr x = _ at p
    rw [p,m]
    rfl


end Libp2p.StreamFree.ARM64
