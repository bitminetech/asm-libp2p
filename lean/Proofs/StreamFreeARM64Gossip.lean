import Proofs.StreamFreeARM64Record
namespace Libp2p.StreamFree.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

theorem gossipRun (e : CallBoundary b s q) (d : Live s t (b+204)) (mem : t.mem = detached b s q)
    (prior : Stable (Rest s q) (saved s) (detached b s q)) (st : ptr t = ptr s) (input : arg t = arg s)
    (dest : t.readReg64 .x2 = word (gossip q)) (more : word (gossip q) ≠ 0)
    (num : t.readReg64 .x4 = index q) (noneVal : t.readReg64 .x5 = -1) :
    ∃ u, Part b s q (gossipPath) t u ∧ Live s u (b+260) ∧ u.mem = result b s q ∧ ptr u = ptr s ∧ arg u = arg s ∧ Stable (Rest s q) (saved s) (result b s q) := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have h : Stable (Rest s q) (saved s) (detached b s q) := prior
  have ch := allChanges h
  have im := loaded e ch
  have v136 := (argKeep e ch 136 (by decide)).trans (e.fields.outbound more)
  have r136 := ch.2.1 _ _ (e.inputR 136 (by decide))
  have fit : (gossip q)+80+8 ≤ q.extent := by have := e.valid.gossipFit; omega
  have wgossip80eq : ptr s+word (gossip q)+80 = ptr s + word ((gossip q)+80) := by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  have w : s.mem.canWrite (ptr s+word (gossip q)+80) 8 = true := by rw [wgossip80eq]; exact grantWord e _ fit
  have wgossip80 := (ch.2.2.1 _ _).trans w
  have h := stateWord (v:=disconnect q q.outbound) h _ fit wgossip80eq
  have ch := allChanges h
  have wgossip80im := loaded e ch
  have v152 := (argKeep e ch 152 (by decide)).trans (e.fields.ready more)
  have r152 := ch.2.1 _ _ (e.inputR 152 (by decide))
  have fit : (gossip q)+72+8 ≤ q.extent := by have := e.valid.gossipFit; omega
  have wgossip72eq : ptr s+word (gossip q)+72 = ptr s + word ((gossip q)+72) := by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  have w : s.mem.canWrite (ptr s+word (gossip q)+72) 8 = true := by rw [wgossip72eq]; exact grantWord e _ fit
  have wgossip72 := (ch.2.2.1 _ _).trans w
  have h := stateWord (v:=readiness q) h _ fit wgossip72eq
  have ch := allChanges h
  have wgossip72im := loaded e ch
  have v144 := (argKeep e ch 144 (by decide)).trans (e.fields.inbound more)
  have r144 := ch.2.1 _ _ (e.inputR 144 (by decide))
  have fit : (gossip q)+88+8 ≤ q.extent := by have := e.valid.gossipFit; omega
  have wgossip88eq : ptr s+word (gossip q)+88 = ptr s + word ((gossip q)+88) := by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  have w : s.mem.canWrite (ptr s+word (gossip q)+88) 8 = true := by rw [wgossip88eq]; exact grantWord e _ fit
  have wgossip88 := (ch.2.2.1 _ _).trans w
  have h := stateWord (v:=disconnect q q.inbound) h _ fit wgossip88eq
  have ch := allChanges h
  have wgossip88im := loaded e ch
  have final : Stable (Rest s q) (saved s) (result b s q) := by
    unfold result reference
    rw [if_neg more]
    exact h
  have sameResult : result b s q = leave Memory.write64 (ptr s) q (detached b s q) := by unfold result reference; rw [if_neg more]; rfl
  simp [disconnect,readiness,State.spAligned,stack,word,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im st input dest more num noneVal v136 r136 wgossip80 wgossip80im v152 r152 wgossip72 wgossip72im v144 r144 wgossip88 wgossip88im
  let path := gossipPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+260) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = result b s q ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s := by
    simp [path,gossipPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,st,input,dest,more,num,noneVal,v136,r136,wgossip80,wgossip80im,v152,r152,wgossip72,wgossip72im,v144,r144,wgossip88,wgossip88im,disconnect,readiness,OnStreamClose.ARM64.compare_z,sameResult,leave]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,?_⟩
  · unfold Part
    rw [← show trace b t (gossipPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,gossipPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,st,input,dest,more,num,noneVal,v136,r136,wgossip80,wgossip80im,v152,r152,wgossip72,wgossip72im,v144,r144,wgossip88,wgossip88im,disconnect,readiness,OnStreamClose.ARM64.compare_z,sameResult,leave]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide),keepReg i hi 14#5 (by decide),keepReg i hi 15#5 (by decide),
      path,gossipPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,st,input,dest,more,num,noneVal,v136,r136,wgossip80,wgossip80im,v152,r152,wgossip72,wgossip72im,v144,r144,wgossip88,wgossip88im,disconnect,readiness,OnStreamClose.ARM64.compare_z,sameResult,leave]

  · exact ⟨args.1,args.2.1,args.2.2,final⟩

end Libp2p.StreamFree.ARM64
