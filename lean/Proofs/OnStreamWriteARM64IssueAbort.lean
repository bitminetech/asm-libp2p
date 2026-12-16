import Proofs.OnStreamWriteARM64CalleeMemory
namespace Libp2p.OnStreamWrite.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)
attribute [local instance] AppStream.ARM64.fixedPlacement AppStream.ARM64.fixedStream

theorem issueAbort (e : CallBoundary b s q) (d : Live s t (b+112))
    (mem : t.mem = beforeAbort b s q) (h : Stable (Rest s q) (saved s) (beforeAbort b s q)) :
    ∃ u, Part b s q abortPath t u ∧ ChildArgs s u ((beforeAbort b s q).write64 (frame s+72) 4) (b-2208) (b+136) (frame s+56) (actions s) ∧
    ambient u = ambient {s with sp := frame s} ∧ Kept s u := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega

  have h' : Stable (Rest s q) (saved s) ((beforeAbort b s q).write64 (frame s+72) 4) :=
    h.word (fun _ w => .inr (.inl (innerWord s 32 (by decide) w)))
  have im := loaded e (allChanges h)
  have im' := loaded e (allChanges h')
  have w := (grantStack e h 72 (by decide)).2
  have r1 := (grantStack e h' 16 (by decide)).1
  have r2 := (grantStack e h' 32 (by decide)).1
  have p1 := keep16 e h'
  have p2 := keep32 e h'

  simp [State.spAligned,stack,word,ptr,arg,actions,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,prepared] at fp a im im' w r1 r2 p1 p2
  have loc : Located b t abortPath ∧ trace b t abortPath = abortPath.map (event b s q) ∧
      ChildArgs s (roll b t abortPath) ((beforeAbort b s q).write64 (frame s+72) 4) (b-2208) (b+136) (frame s+56) (actions s) := by
    simp [abortPath,ChildArgs,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,actions,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,prepared,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,a,im,im',w,r1,r2,p1,p2,
      show frame s+40#64+8#64 = frame s+48#64 by bv_omega]
  obtain ⟨run,tr,args⟩ := loc
  refine ⟨_,?_,args,?_,?_⟩
  · unfold Part
    rw [← tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [abortPath,roll,scalar,State.setPC,State.setMem,State.writeReg64,ambient]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [abortPath,roll,scalar,State.setPC,State.setMem,State.writeReg64,Reg.lr,
      State.readReg64,RegFile.read,RegFile.write,ha,hb,hc,
      keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide)]

end Libp2p.OnStreamWrite.ARM64
