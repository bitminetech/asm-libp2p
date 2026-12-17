import Proofs.StreamFreeX86_64Work
namespace Libp2p.StreamFree.X86_64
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

theorem joinKept (l : Kept s t) (r : Kept t u) : Kept s u := by
  unfold Kept at *
  grind

theorem resetReturn (e : Boundary r b s q) :
    ∃ x v, Part r b s q startPath s x ∧ Piece r b s q x v .reset ∧
      Live s v (b+18) ∧ v.mem = queued b s q := by
  obtain ⟨x,part,pc,run,sp,regs,m,p,y⟩ := start e
  have atCall : QueueArgs b s x q := by
    refine ⟨pc,run,sp,?_,p,y,m,regs.2.2.2.2.2.2.2.2.2.1⟩
    unfold ret
    rw [m,sp]
    exact stored _ _ _
  have ent := e.resetEntry x atCall
  obtain ⟨v,ran,abi,_,done,_⟩ := StreamReset.X86_64.verified ent
  refine ⟨x,v,part,⟨atCall,ent,ran⟩,?_,?_⟩
  · refine ⟨abi.2.1.trans atCall.ret,abi.2.2.2,?_,joinKept regs abi.1⟩
    rw [abi.2.2.1,sp,link,BitVec.sub_add_cancel]
  · refine done.trans ?_
    unfold StreamReset.X86_64.result StreamReset.X86_64.spills StreamReset.X86_64.initialFrame StreamReset.X86_64.marshal StreamReset.X86_64.frame
    change x.regs.rdi = _ at p
    unfold StreamReset.X86_64.slot
    rw [p,m,sp]
    rfl

theorem rpcReturn (e : Boundary r b s q) (d : Live s t (b+18)) (mem : t.mem = queued b s q) :
    ∃ x v, Part r b s q rpcPath t x ∧ Piece r b s q x v .rpc ∧
      Live s v (b+36) ∧ v.mem = freed b s q := by
  obtain ⟨x,part,pc,run,sp,regs,m,p,y⟩ := rpcCall e d mem (afterQueue e)
  have atCall : RpcArgs b s x q := by
    refine ⟨pc,run,sp,?_,p,y,m,regs.2.2.2.2.2.2.2.2.2.1⟩
    unfold ret
    rw [m,sp]
    exact stored _ _ _
  have ent := e.rpcEntry x atCall
  obtain ⟨v,ran,abi,_,done,_⟩ := HeapFree.X86_64.verified ent
  refine ⟨x,v,part,⟨atCall,ent,ran⟩,?_,?_⟩
  · refine ⟨abi.2.1.trans atCall.ret,abi.2.2.2,?_,joinKept regs abi.1⟩
    rw [abi.2.2.1,sp,link,BitVec.sub_add_cancel]
  · refine done.trans ?_
    unfold HeapFree.X86_64.result
    change x.regs.rdi = _ at p
    rw [p,m]
    rfl

theorem proposalsReturn (e : Boundary r b s q) (d : Live s t (b+36)) (mem : t.mem = freed b s q) :
    ∃ x v, Part r b s q propsPath t x ∧ Piece r b s q x v .proposals ∧
      Live s v (b+54) ∧ v.mem = released b s q := by
  obtain ⟨x,part,pc,run,sp,regs,m,p,y⟩ := propsCall e d mem (afterRpc e)
  have atCall : ProposalsArgs b s x q := by
    refine ⟨pc,run,sp,?_,p,y,m,regs.2.2.2.2.2.2.2.2.2.1⟩
    unfold ret
    rw [m,sp]
    exact stored _ _ _
  have ent := e.proposalsEntry x atCall
  obtain ⟨v,ran,abi,_,done,_⟩ := HeapFree.X86_64.verified ent
  refine ⟨x,v,part,⟨atCall,ent,ran⟩,?_,?_⟩
  · refine ⟨abi.2.1.trans atCall.ret,abi.2.2.2,?_,joinKept regs abi.1⟩
    rw [abi.2.2.1,sp,link,BitVec.sub_add_cancel]
  · refine done.trans ?_
    unfold HeapFree.X86_64.result
    change x.regs.rdi = _ at p
    rw [p,m]
    rfl


end Libp2p.StreamFree.X86_64
