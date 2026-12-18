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


theorem stepP3b (e : Boundary r b s q v) (i j : Nat) : Progress r b s q v (.p3b i j) := by
  intro ok t w initial
  obtain ⟨d,pc,sp,cur⟩ := initial
  obtain ⟨⟨state,peerAt,peers,rowAt⟩,topicAt,topics⟩ := cur
  have im := loaded e (allChanges d.stable)
  obtain ⟨hi,hj⟩ := ok
  have linkW := e.linkW
  have canCall := e.childCanonical
  have returnWord : read (write t.mem (link s) (resume b (.p3b i j))) (link s) = resume b (.p3b i j) := stored _ _ _
  simp [word,ptr,view,location,Edge.src,Edge.dst,resume,decayBase,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,read,write,ret,link] at topicAt topics state peerAt peers rowAt pc sp im linkW canCall returnWord
  let y := roll t (code (.p3b i j))
  have test : Located b t (code (.p3b i j)) ∧
      trace t (code (.p3b i j)) = traceAt b (ptr s) (frame s) q (.p3b i j) ∧
      (∀ o ∈ traceAt b (ptr s) (frame s) q (.p3b i j), permits r o) ∧
      Same t y ∧
      y.mem = write t.mem (link s) (resume b (.p3b i j)) ∧
      Prepared b s q (.p3b i j) (⟨row q i j + 40,topic q j + 432⟩) y := by
    have expanded : traceAt b (ptr s) (frame s) q (.p3b i j) = (code (.p3b i j)).map (event b (ptr s) (frame s) q 0 0) := rfl
    rw [expanded]
    simp [y,code,event,trace,Located,roll,Same,Ready,registers,cursor,Prepared,behaviour,Preserved,word,ptr,view,location,Edge.src,Edge.dst,resume,decayBase,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,read,write,ret,link,
      effect,load,store,callEffect,permits,observationAt,offsets,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,
      topicAt,topics,state,peerAt,peers,rowAt,pc,sp,im,linkW,canCall,returnWord,d.running]
  obtain ⟨loc,tr,perm,same,mem,rd⟩ := test
  have run : Segment r b t (traceAt b (ptr s) (frame s) q (.p3b i j)) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  have slot : Slot q (⟨row q i j + 40,topic q j + 432⟩) := .topic i j hi hj _ (by simp [counters])
  obtain ⟨u,child,fr,ready⟩ := invoke e (k:=(.p3b i j)) ⟨hi,hj⟩ rfl slot rfl
    (keepLink e d same mem) rd
  exact ⟨u,⟨y,run,child⟩,fr,ready⟩

end Libp2p.ScoreDecay.X86_64
