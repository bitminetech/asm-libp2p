import Proofs.OnStreamCloseX86_64Ready
import Proofs.ScoreDecayX86_64Carry
namespace Libp2p.ScoreDecay.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {v w : Store} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


theorem stepBump (e : Boundary r b s q v) (i : Nat) : Progress r b s q v (.bump i) := by
  intro ok t w initial
  obtain ⟨d,pc,sp,cur⟩ := initial
  obtain ⟨state,peerAt,peers,rowAt⟩ := cur
  have im := loaded e (allChanges d.stable)
  change i < q.peerCount at ok
  have can60 := e.branches 36 (by decide)
  have dec := decrement ok
  have np := advancePeer (ptr s) q i
  have nr := nextPeer q i
  simp [word,ptr,view,location,Edge.src,Edge.dst,resume,decayBase,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,read,write,ret,link] at state peerAt peers rowAt pc sp im can60 dec np nr
  let y := roll t (code (.bump i))
  have test : Located b t (code (.bump i)) ∧
      trace t (code (.bump i)) = traceAt b (ptr s) (frame s) q (.bump i) ∧
      (∀ o ∈ traceAt b (ptr s) (frame s) q (.bump i), permits r o) ∧
      Same t y ∧
      y.mem = t.mem ∧
      Ready b s q y (.outer (i+1)) := by
    have expanded : traceAt b (ptr s) (frame s) q (.bump i) = (code (.bump i)).map (event b (ptr s) (frame s) q 0 0) := rfl
    rw [expanded]
    have jmp (f : Cpu) (run : f.ms = none) :
        X86.step (instructions[60]?.getD default) f = f.setRipChecked (f.rip+5+18446744073709551362#64) := backward60 f run
    simp [y,code,event,trace,Located,roll,Same,Ready,registers,cursor,Prepared,behaviour,Preserved,word,ptr,view,location,Edge.src,Edge.dst,resume,decayBase,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,read,write,ret,link,
      effect,load,store,callEffect,permits,observationAt,offsets,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,jmp,
      state,peerAt,peers,rowAt,pc,sp,im,can60,dec,np,nr,d.running]
  obtain ⟨loc,tr,perm,same,mem,rd⟩ := test
  have run : Segment r b t (traceAt b (ptr s) (frame s) q (.bump i)) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  exact ⟨y,⟨y,run,rfl⟩,keepSame d same mem,rd⟩

end Libp2p.ScoreDecay.X86_64
