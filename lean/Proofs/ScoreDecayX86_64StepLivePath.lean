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


theorem stepLive (e : Boundary r b s q v) (i : Nat) : Progress r b s q v (.live i) := by
  intro ok t w initial
  obtain ⟨d,pc,sp,cur⟩ := initial
  obtain ⟨state,peerAt,peers,rowAt⟩ := cur
  have im := loaded e (allChanges d.stable)
  obtain ⟨hi,h0⟩ := ok
  have nonzero := present e.valid.peers hi
  have rd11 := metaRead e (t:=t) (allChanges d.stable) d.data (.header i hi)
  have rd15 := metaRead e (t:=t) (allChanges d.stable) d.data .topics
  have rd17 := metaRead e (t:=t) (allChanges d.stable) d.data .topicCount
  have can10 := e.branches 290 (by decide)
  have can14 := e.branches 260 (by decide)
  have atZero := show topic q 0 = q.topics by simp [topic]
  simp [word,ptr,view,location,Edge.src,Edge.dst,resume,decayBase,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,read,write,ret,link] at state peerAt peers rowAt pc sp im h0 nonzero rd11 rd15 rd17 can10 can14 atZero
  let y := roll t (code (.live i))
  have test : Located b t (code (.live i)) ∧
      trace t (code (.live i)) = traceAt b (ptr s) (frame s) q (.live i) ∧
      (∀ o ∈ traceAt b (ptr s) (frame s) q (.live i), permits r o) ∧
      Same t y ∧
      y.mem = t.mem ∧
      Ready b s q y (.inner i 0) := by
    have expanded : traceAt b (ptr s) (frame s) q (.live i) = (code (.live i)).map (event b (ptr s) (frame s) q i 0) := rfl
    rw [expanded]
    simp [y,code,event,trace,Located,roll,Same,Ready,registers,cursor,Prepared,behaviour,Preserved,word,ptr,view,location,Edge.src,Edge.dst,resume,decayBase,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,read,write,ret,link,
      effect,load,store,callEffect,permits,observationAt,offsets,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,
      state,peerAt,peers,rowAt,pc,sp,im,h0,nonzero,rd11,rd15,rd17,can10,can14,atZero,d.running]
    exact BitVec.add_comm _ _
  obtain ⟨loc,tr,perm,same,mem,rd⟩ := test
  have run : Segment r b t (traceAt b (ptr s) (frame s) q (.live i)) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  exact ⟨y,⟨y,run,rfl⟩,keepSame d same mem,rd⟩

end Libp2p.ScoreDecay.X86_64
