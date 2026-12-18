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


theorem stepExit (e : Boundary r b s q v) : Progress r b s q v (.exit) := by
  intro ok t w initial
  obtain ⟨d,pc,sp,cur⟩ := initial
  obtain ⟨state,peerAt,peers,rowAt⟩ := cur
  have im := loaded e (allChanges d.stable)
  have can10 := e.branches 290 (by decide)
  have pairKeep := preservedPair e d.stable
  have stack8 := (e.stack 8 (by decide)).1
  have stack16 := (e.stack 16 (by decide)).1
  have returnR := e.returnR
  have canRet := e.canonicalRet
  simp [word,ptr,view,location,Edge.src,Edge.dst,resume,decayBase,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,read,write,ret,link,frame,pair,firstPush] at state peerAt peers rowAt pc sp im can10 pairKeep stack8 stack16 returnR canRet
  let y := roll t (code (.exit))
  have test : Located b t (code (.exit)) ∧
      trace t (code (.exit)) = traceAt b (ptr s) (frame s) q (.exit) ∧
      (∀ o ∈ traceAt b (ptr s) (frame s) q (.exit), permits r o) ∧
      y.mem = t.mem ∧
      y.regs.rax = 0 ∧
      Preserved s y := by
    have expanded : traceAt b (ptr s) (frame s) q (.exit) = (code (.exit)).map (event b (ptr s) (frame s) q 0 0) := rfl
    rw [expanded]
    simp [y,code,event,trace,Located,roll,Same,Ready,registers,cursor,Prepared,behaviour,Preserved,word,ptr,view,location,Edge.src,Edge.dst,resume,decayBase,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,read,write,ret,link,frame,pair,firstPush,
      effect,load,store,callEffect,permits,observationAt,offsets,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,
      state,peerAt,peers,rowAt,pc,sp,im,can10,pairKeep,stack8,stack16,returnR,canRet,d.running]
    exact ⟨rfl,d.kept.1,d.kept.2.1,d.kept.2.2.1,d.kept.2.2.2,d.fp,d.vectors⟩
  obtain ⟨loc,tr,perm,mem,rv,abi⟩ := test
  have run : Segment r b t (traceAt b (ptr s) (frame s) q (.exit)) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  refine ⟨y,⟨y,run,rfl⟩,rv,abi,?_,?_⟩
  · unfold Footprint; rw [mem]; exact foot d
  · rw [mem]; exact d.data

end Libp2p.ScoreDecay.X86_64
