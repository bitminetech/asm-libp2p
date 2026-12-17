import Proofs.HeapAllocX86_64Start
import Proofs.OnAcceptedX86_64Undo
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





theorem freeResult (args : UndoArgs b s u q) :
    ConnFree.X86_64.result (b-62400) u q.release = release b s q (configured b s q) := by
  have p := args.state

  change u.regs.rdi = ptr s at p
  unfold ConnFree.X86_64.result ConnFree.X86_64.slot ConnFree.X86_64.frame
  rw [args.mem,args.sp,p]
  rfl

theorem releaseSlot (e : Boundary r b s q) (fail : drop q)
    (d : Live s t (b+271)) (mem : t.mem = configured b s q)
    (h : Stable (Rest s q) (ins s) (configured b s q)) (state : ptr t = ptr s) :
    ∃ x v, Part r b s q undoPath t x ∧ Piece r b s q x v .free ∧
      Live s v (b+281) ∧ v.mem = release b s q (configured b s q) ∧
      Stable (Rest s q) (ins s) v.mem := by

  obtain ⟨x,part,pc,run,sp,regs,m,p,y⟩ := freeCall e d mem h state
  have atCall : UndoArgs b s x q := by
    refine ⟨pc,run,sp,?_,p,y,m,regs.2.2.2.2.2.2.2.2.2.1⟩
    unfold ret
    rw [m,sp]
    exact stored _ _ _
  have ent := e.releaseEntry fail x atCall
  obtain ⟨v,freed,abi,_,done,foot,_⟩ := ConnFree.X86_64.verified ent
  refine ⟨x,v,part,⟨fail,atCall,ent,freed⟩,?_,done.trans (freeResult atCall),?_⟩

  · refine ⟨abi.2.1.trans atCall.ret,abi.2.2.2,?_,joinKept regs abi.1⟩
    rw [abi.2.2.1,sp,link,BitVec.sub_add_cancel]
  · unfold ConnFree.X86_64.Footprint at foot
    rw [m] at foot
    apply chain (wrote h (p:=link s) (v:=b+281) (fun _ a => .inl a))
    apply weaken (P:=ConnFree.X86_64.owned x q.release) foot
    intro a g
    change Region (x.regs.rsp-16) 16 a ∨ Region (ptr x) q.release.heap.extent a at g
    rw [sp,p,e.valid.extent fail] at g
    rcases g with ⟨i,hi,rfl⟩|g
    · exact .inr (.inr (.inl ⟨i+64,by omega,by rw [BitVec.ofNat_add]; bv_omega⟩))
    · exact .inr (.inr (.inr (.inl g)))

end Libp2p.OnAccepted.X86_64
