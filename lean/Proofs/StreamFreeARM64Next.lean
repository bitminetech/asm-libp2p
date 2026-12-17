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

theorem nextRun (e : CallBoundary b s q) (d : Live s t (b+124)) (mem : t.mem = retired b s q)
    (prior : Stable (Rest s q) (saved s) (retired b s q)) (st : ptr t = ptr s) (input : arg t = arg s)
    (dest : t.readReg64 .x2 = word (right q)) (more : word (right q) ≠ 0) :
    ∃ u, Part b s q (nextPath) t u ∧ Live s u (b+136) ∧ u.mem = unlinked b s q ∧ ptr u = ptr s ∧ arg u = arg s ∧ Stable (Rest s q) (saved s) (unlinked b s q) := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have h : Stable (Rest s q) (saved s) (retired b s q) := prior
  have ch := allChanges h
  have im := loaded e ch
  have v104 := (argKeep e ch 104 (by decide)).trans e.fields.before
  have r104 := ch.2.1 _ _ (e.inputR 104 (by decide))
  have fit : (right q)+8 ≤ q.extent := by have := e.valid.rightFit; omega
  have wright0eq : ptr s+word (right q) = ptr s + word ((right q)) := by rfl
  have w : s.mem.canWrite (ptr s+word (right q)) 8 = true := by rw [wright0eq]; exact grantWord e _ fit
  have wright0 := (ch.2.2.1 _ _).trans w
  have h := stateWord (v:=q.prev) h _ fit wright0eq
  have ch := allChanges h
  have wright0im := loaded e ch
  have final : Stable (Rest s q) (saved s) (unlinked b s q) := by
    simpa only [unlinked,unlink,if_neg more] using h
  simp [disconnect,readiness,State.spAligned,stack,word,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im st input dest more v104 r104 wright0 wright0im
  let path := nextPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+136) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = unlinked b s q ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s := by
    simp [path,nextPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,st,input,dest,more,v104,r104,wright0,wright0im,disconnect,readiness,OnStreamClose.ARM64.compare_z,unlinked,unlink]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,?_⟩
  · unfold Part
    rw [← show trace b t (nextPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,nextPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,st,input,dest,more,v104,r104,wright0,wright0im,disconnect,readiness,OnStreamClose.ARM64.compare_z,unlinked,unlink]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide),keepReg i hi 14#5 (by decide),keepReg i hi 15#5 (by decide),
      path,nextPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,st,input,dest,more,v104,r104,wright0,wright0im,disconnect,readiness,OnStreamClose.ARM64.compare_z,unlinked,unlink]

  · exact ⟨args.1,args.2.1,args.2.2,final⟩

end Libp2p.StreamFree.ARM64
