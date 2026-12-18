import Proofs.StreamOpenX86_64PathClear
import Proofs.StreamOpenX86_64PathReturned
import Proofs.StreamOpenX86_64PathUnused
import Proofs.StreamOpenX86_64Finish
import Proofs.StreamOpenX86_64Reserve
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



theorem abort (e : Boundary r b s q) (d : Live s t (b+555))
    (st : Stable (Rest s q) (saved s) t.mem) (eq : write t.mem (out s) 0 = result b s q) :
    ∃ u, Chain r b s q t u failure ∧ Done b s u q := by
  obtain ⟨v,p,h,mem,val⟩ := stepClear e d rfl st
  obtain ⟨u,f,abi,ok,r0,foot⟩ := finish e h mem st 0 val
  exact ⟨u,⟨v,p,u,f,rfl⟩,abi,ok,r0.trans eq,foot⟩

theorem noSlot (e : Boundary r b s q) (zero : slot q = 0) (d : Live s t (b+536))
    (mem : t.mem = allocated b s q) (st : Stable (Rest s q) (saved s) (allocated b s q)) :
    ∃ u, Chain r b s q t u (.code unusedPath :: .drop :: failure) ∧
      Done b s u q ∧ HeapFree.Outcome q.unused := by
  obtain ⟨v,part,pc,running,sp,held,memory,p0,p1⟩ := stepUnused e d mem st
  have passed : v.mem = (write (dropMem b s q) (link s) (b+555)) := memory
  have back : ret v = (b+555) := by
    unfold ret
    rw [sp,passed]
    exact stored _ _ _
  have args : dropArgs b s v q := ⟨pc,running,sp,back,p0,p1,passed,held.2.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨w,run,h,st1,_,eq,freed⟩ := afterDrop e zero args held st
  have outEq : write w.mem (out s) 0 = result b s q := by
    rw [eq,result,reference]
    simp only [if_pos zero]
    rfl
  obtain ⟨x,f,done⟩ := abort e h st1 outEq
  exact ⟨x,⟨v,part,w,run,f⟩,done,freed⟩

theorem released (b : Word) (s : Cpu) (h : release q) :
    write (StreamFree.X86_64.result (b-928) (invoke s (b+534) (frame s+64) 0 (disposeMem b s q)) q.cleanup) (out s) 0 = result b s q := by
  by_cases z : StreamMsOut.status (hello q) ≠ 0
  · simp only [result,reference,if_neg h.1,if_pos z,disposeMem,abandoned]
    rfl
  · have g := h.2.resolve_left z
    simp only [result,reference,if_neg h.1,if_neg z,if_pos g,disposeMem,abandoned]
    rfl

theorem accepted (b : Word) (s : Cpu) (h : ready q) (ok : StreamPropose.status q.offer = 0) :
    write (offered b s q) (out s) (slot q) = result b s q := by
  simp only [result,reference,if_neg h.1,if_neg (not_not_intro h.2),if_neg (not_not_intro ok)]
  rfl

end Libp2p.StreamOpen.X86_64
