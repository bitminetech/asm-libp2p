import Proofs.McDropTailX86_64Middle
namespace Libp2p.McDropTail.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem delete (e : Boundary r b s q) (nz : q.used ≠ 0) (h : ToDel b s t q) :
    ∃ u, IdxDel.X86_64.Segment r (b-1744) t (delTrace b s q) u ∧ Resume b s u q := by
  obtain ⟨u,run,abi,status,mem,foot⟩ := IdxDel.X86_64.verified (delEntry e nz h)
  have ra := delReturn h
  obtain ⟨fix,sp,_,idx,key,tab,m⟩ := h
  change t.regs.rdi = _ at idx
  change t.regs.rsi = _ at key
  unfold IdxDel.X86_64.Run IdxDel.X86_64.events at run
  rw [idx,key,tab,sp] at run
  refine ⟨_,run,fix.next abi,?_,abi.2.1.trans ra,status,?_,?_⟩
  · rw [abi.2.2.1,sp,slot]
    bv_omega
  · rw [mem,IdxDel.X86_64.result,idx,m,result,reference,if_neg nz]
    rfl
  · have st := widenPrior (pushed s b q)
    rw [← m] at st
    intro a ha
    refine (foot _ ?_).trans (st _ ha)
    unfold IdxDel.X86_64.owned
    rw [idx]
    exact fun x => ha (.inr x)

end Libp2p.McDropTail.X86_64
