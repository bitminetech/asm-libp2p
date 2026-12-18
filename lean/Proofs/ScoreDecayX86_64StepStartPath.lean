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


theorem stepStart (e : Boundary r b s q v) : Progress r b s q v (.start) := by
  intro ok t w initial
  obtain ⟨rfl,rfl⟩ := initial
  have rd4 := metaRead e (t:={s with mem := pair s}) (weaken (paired s) (fun _ h => .inl (.inl h))) (atPair e) .peers
  have rd6 := metaRead e (t:={s with mem := pair s}) (weaken (paired s) (fun _ h => .inl (.inl h))) (atPair e) .peerCount
  have rd7 := metaRead e (t:={s with mem := pair s}) (weaken (paired s) (fun _ h => .inl (.inl h))) (atPair e) .rows
  have stack0 := e.stack 8 (by decide)
  have stack1 := e.stack 16 (by decide)
  have imPush := loaded e (weaken (pushed s) (fun _ h => .inl (.inl h)))
  have imPair := loaded e (weaken (paired s) (fun _ h => .inl (.inl h)))
  have peer0 : peer q 0 = q.peers := by simp [peer]
  have row0 : row q 0 0 = q.rows := by simp [row]
  simp [word,ptr,view,location,Edge.src,Edge.dst,resume,decayBase,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,read,write,ret,link,frame,pair,firstPush] at rd4 rd6 rd7 stack0 stack1 imPush imPair peer0 row0
  let y := roll s (code (.start))
  have test : Located b s (code (.start)) ∧
      trace s (code (.start)) = traceAt b (ptr s) (frame s) q (.start) ∧
      (∀ o ∈ traceAt b (ptr s) (frame s) q (.start), permits r o) ∧
      Same s y ∧
      y.mem = pair s ∧
      Ready b s q y (.outer 0) := by
    have expanded : traceAt b (ptr s) (frame s) q (.start) = (code (.start)).map (event b (ptr s) (frame s) q 0 0) := rfl
    rw [expanded]
    simp [y,code,event,trace,Located,roll,Same,Ready,registers,cursor,Prepared,behaviour,Preserved,word,ptr,view,location,Edge.src,Edge.dst,resume,decayBase,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,read,write,ret,link,frame,pair,firstPush,
      effect,load,store,callEffect,permits,observationAt,offsets,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,
      rd4,rd6,rd7,stack0,stack1,imPush,imPair,peer0,row0,e.live,e.entry,e.codeImage]
    exact ⟨BitVec.add_comm _ _, BitVec.add_comm _ _⟩
  obtain ⟨loc,tr,perm,same,mem,rd⟩ := test
  have run : Segment r b s (traceAt b (ptr s) (frame s) q (.start)) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  refine ⟨y,⟨y,run,rfl⟩,?_,rd⟩
  refine ⟨?_,?_,same.1,?_,?_,?_⟩
  · rw [mem]; exact self _ _
  · rw [mem]; exact atPair e
  · exact ⟨same.2.1,same.2.2.1,same.2.2.2.1,same.2.2.2.2.1⟩
  · unfold Decay.X86_64.fpEnvironment
    rw [same.2.2.2.2.2.1]; exact e.floating
  · intro i _
    unfold Cpu.getXmm
    rw [same.2.2.2.2.2.2]

end Libp2p.ScoreDecay.X86_64
