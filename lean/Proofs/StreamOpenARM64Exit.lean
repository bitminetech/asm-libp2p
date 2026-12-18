import Proofs.StreamOpenARM64PathClear
import Proofs.StreamOpenARM64PathReturned
import Proofs.StreamOpenARM64PathUnused
import Proofs.StreamOpenARM64Finish
import Proofs.StreamOpenARM64Reserve
import Proofs.StreamOpenARM64Resume
namespace Libp2p.StreamOpen.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)



theorem abort (e : CallBoundary b s q) (d : Live s t (b+420))
    (st : Stable (Rest s q) (saved s) t.mem) (eq : Memory.write64 t.mem (out s) 0 = result b s q) :
    ∃ u, Chain b s q t u failure ∧ Done b s u q := by
  obtain ⟨v,p,h,mem,val⟩ := stepClear e d rfl st
  obtain ⟨u,f,abi,ok,r0,foot⟩ := finish e h mem st 0 val
  exact ⟨u,⟨v,p,u,f,rfl⟩,abi,ok,r0.trans eq,foot⟩

theorem noSlot (e : CallBoundary b s q) (zero : slot q = 0) (d : Live s t (b+404))
    (mem : t.mem = allocated b s q) (st : Stable (Rest s q) (saved s) (allocated b s q)) :
    ∃ u, Chain b s q t u (.code unusedPath :: .drop :: failure) ∧
      Done b s u q ∧ HeapFree.Outcome q.unused := by
  obtain ⟨v,part,held,memory,p0,p1,lr⟩ := stepUnused e d mem st
  have passed : v.mem = (dropMem b s q) := memory
  have args : dropArgs b s v q := ⟨held.pc,held.running,held.sp,lr,p0,p1,held.fp,passed⟩
  obtain ⟨w,run,h,st1,_,eq,freed⟩ := afterDrop e zero args held st
  have outEq : Memory.write64 w.mem (out s) 0 = result b s q := by
    rw [eq,result,reference]
    simp only [if_pos zero]
    rfl
  obtain ⟨x,f,done⟩ := abort e h st1 outEq
  exact ⟨x,⟨v,part,w,run,f⟩,done,freed⟩

theorem released (b : Word) (s : State) (h : release q) :
    Memory.write64 (StreamFree.ARM64.result (b-912) (invoke s (b+400) (frame s+48) 0 (disposeMem b s q)) q.cleanup) (out s) 0 = result b s q := by
  by_cases z : StreamMsOut.status (hello q) ≠ 0
  · simp only [result,reference,if_neg h.1,if_pos z,disposeMem,abandoned]
    rfl
  · have g := h.2.resolve_left z
    simp only [result,reference,if_neg h.1,if_neg z,if_pos g,disposeMem,abandoned]
    rfl

theorem accepted (b : Word) (s : State) (h : ready q) (ok : StreamPropose.status q.offer = 0) :
    Memory.write64 (offered b s q) (out s) (slot q) = result b s q := by
  simp only [result,reference,if_neg h.1,if_neg (not_not_intro h.2),if_neg (not_not_intro ok)]
  rfl

end Libp2p.StreamOpen.ARM64
