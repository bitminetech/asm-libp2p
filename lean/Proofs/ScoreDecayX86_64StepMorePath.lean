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


theorem stepMore (e : Boundary r b s q v) (i j : Nat) : Progress r b s q v (.more i j) := by
  intro ok t w initial
  obtain ⟨d,pc,sp,cur⟩ := initial
  obtain ⟨⟨state,peerAt,peers,rowAt⟩,topicAt,topics⟩ := cur
  have im := loaded e (allChanges d.stable)
  obtain ⟨hi,hj⟩ := ok
  have can49 := e.branches 78 (by decide)
  have dec := decrement hj
  have nt := advanceTopic (ptr s) q j
  have nr := advanceRow (ptr s) q i j
  simp [word,ptr,view,location,Edge.src,Edge.dst,resume,decayBase,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,read,write,ret,link] at topicAt topics state peerAt peers rowAt pc sp im can49 dec nt nr
  let y := roll t (code (.more i j))
  have test : Located b t (code (.more i j)) ∧
      trace t (code (.more i j)) = traceAt b (ptr s) (frame s) q (.more i j) ∧
      (∀ o ∈ traceAt b (ptr s) (frame s) q (.more i j), permits r o) ∧
      Same t y ∧
      y.mem = t.mem ∧
      Ready b s q y (.inner i (j+1)) := by
    have expanded : traceAt b (ptr s) (frame s) q (.more i j) = (code (.more i j)).map (event b (ptr s) (frame s) q 0 0) := rfl
    rw [expanded]
    have jmp (f : Cpu) (run : f.ms = none) :
        X86.step (instructions[49]?.getD default) f = f.setRipChecked (f.rip+5+18446744073709551462#64) := backward49 f run
    simp [y,code,event,trace,Located,roll,Same,Ready,registers,cursor,Prepared,behaviour,Preserved,word,ptr,view,location,Edge.src,Edge.dst,resume,decayBase,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,read,write,ret,link,
      effect,load,store,callEffect,permits,observationAt,offsets,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,jmp,
      topicAt,topics,state,peerAt,peers,rowAt,pc,sp,im,can49,dec,nt,nr,d.running]
  obtain ⟨loc,tr,perm,same,mem,rd⟩ := test
  have run : Segment r b t (traceAt b (ptr s) (frame s) q (.more i j)) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  exact ⟨y,⟨y,run,rfl⟩,keepSame d same mem,rd⟩

end Libp2p.ScoreDecay.X86_64
