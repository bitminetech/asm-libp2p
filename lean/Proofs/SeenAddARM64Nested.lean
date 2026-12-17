import Proofs.SeenAddARM64Work
namespace Libp2p.SeenAdd.ARM64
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

theorem dropReturn (e : CallBoundary b s q) (d : Live s t (b+36))
    (mem : t.mem = ins s) (f : full q) (state : ptr t = ptr s) (input : arg t = arg s) :
    ∃ x v, Part b s q dropPath t x ∧ Piece b s q x v .remove ∧
      Live s v (b+64) ∧ v.mem = removed b s q := by
  obtain ⟨x,part,l,m,p,y,k,o,z⟩ :=
    dropCall e d mem state input
  have atCall : DropArgs b s x q := ⟨⟨l.pc,l.running,l.sp,k,p,y,l.fp,m⟩,o,z⟩
  have ent := e.dropEntry f x atCall
  obtain ⟨v,evicted,abi,_,done,_⟩ := SeenDropTail.ARM64.verified ent
  refine ⟨x,v,part,⟨f,atCall,ent,evicted⟩,?_,?_⟩
  · exact ⟨abi.1.trans k,(congrArg State.status abi.2.1).trans l.running,
      (congrArg State.sp abi.2.1).trans l.sp,(abi.2.2 29 (by decide)).trans l.fp,
      abi.2.1.trans l.env,fun j hi a b c => (abi.2.2 j hi).trans (l.regs j hi a b c)⟩
  · refine done.trans ?_
    change SeenDropTail.reference (dropRequest q) Memory.write32 Memory.write64 (ptr x)
      (x.readReg64 .x3) x.mem = _
    rw [p,z,m,removed,evict,if_pos f]

theorem indexReturn (e : CallBoundary b s q) (d : Live s t (b+64))
    (mem : t.mem = removed b s q) :
    ∃ x v, Part b s q indexPath t x ∧ Piece b s q x v .add ∧
      Live s v (b+88) ∧ v.mem = indexed b s q := by
  obtain ⟨x,part,l,m,p,y,k⟩ :=
    indexCall e d mem ((afterDrop e).rest e)
  have atCall : AddArgs b s x q := ⟨l.pc,l.running,l.sp,k,p,y,l.fp,m⟩
  have ent := e.addEntry x atCall
  let v := IdxAdd.ARM64.roll x (IdxAdd.ARM64.callSites (insert q) q.cells)
  obtain ⟨located,pc,_,done,env,regs⟩ := IdxAdd.ARM64.call_execution ent
  have run : IdxAdd.ARM64.Run (b-720) x v (insert q) q.cells := by
    rw [IdxAdd.ARM64.Run,← IdxAdd.ARM64.public_observations ent]
    exact located.observed
  refine ⟨x,v,part,⟨atCall,ent,run⟩,?_,?_⟩
  · have preserved (j : BitVec 5) (h : 16 ≤ j.toNat) :=
      regs j (by
        intro hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert h <;> decide)
    exact ⟨pc.trans k,(congrArg State.status env).trans l.running,
      (congrArg State.sp env).trans l.sp,(preserved 29 (by decide)).trans l.fp,
      env.trans l.env,fun j hi a b c => (preserved j hi).trans (l.regs j hi a b c)⟩
  · refine done.trans ?_
    change x.readReg64 .x0 = _ at p
    unfold IdxAdd.ARM64.expected IdxAdd.ARM64.output
    rw [p,m]
    rfl

end Libp2p.SeenAdd.ARM64
