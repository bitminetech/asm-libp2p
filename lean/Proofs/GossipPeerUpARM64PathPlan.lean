import Proofs.GossipPeerUpARM64Ranges
namespace Libp2p.GossipPeerUp.ARM64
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



theorem stepPlan (e : CallBoundary b s q) (d : Live s t (b+112))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s q) m)
    (data : Inputs (Memory.read64 m) (ptr s) (arg s) q)  :
    ∃ v, Part b s q planPath t v ∧ Live s v (b+148) ∧
      v.mem = (Memory.write64 m (frame s+48) (conn q)) ∧ v.readReg64 .x0 = ptr s := by
  have im := loaded e (allChanges st)
  have fp := d.fp
  have align := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have g1 := (allChanges st).2.1 _ _ ((e.stack 16 (by decide)).1)
  have v1 := keep16 e st
  have g2 := (allChanges st).2.1 _ _ ((e.stack 32 (by decide)).1)
  have v2 := keep32 e st
  have swap := show peer q + ptr s = ptr s + peer q from BitVec.add_comm _ _
  have g3 := (allChanges st).2.1 _ _ ((peerAccess e 8 (by decide)).1)
  have g4 := (allChanges st).2.1 _ _ ((e.stateRights 1296 (by have := peerRange e.valid; omega)).1)
  have pcfg := data.primary
  have ctbl := data.table
  have ce := connEq q
  have g5 := ((allChanges st).2.2.1 _ _).trans ((e.stack 48 (by decide)).2)
  have st1 := st.word (p:=frame s+48) (v:=conn q) (fun _ h => .inl (by have key : frame s+48 = frame s+48+word 0 := (by unfold word; bv_omega); rw [key] at h; exact subrange 0 (by decide) h))
  simp [word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at g1 v1 g2 v2 swap g3 g4 pcfg ctbl ce g5 fp align im
  let v := roll b t planPath
  have test : Located b t planPath ∧ trace b t planPath = planPath.map (event b s q) ∧
      v.pc = (b+148) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = (Memory.write64 m (frame s+48) (conn q)) ∧ v.readReg64 .x0 = ptr s := by
    simp [v,planPath,d.pc,d.running,d.sp,mem,g1,v1,g2,v2,swap,g3,g4,pcfg,ctbl,ce,g5,fp,align,im,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · rw [← d.env]; simp [ambient,v,planPath,d.pc,d.running,d.sp,mem,g1,v1,g2,v2,swap,g3,g4,pcfg,ctbl,ce,g5,fp,align,im,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    rw [← d.regs i hi ha hb hc]; simp [ha,hb,hc,ne 0#5 (by decide),ne 4#5 (by decide),ne 5#5 (by decide),ne 6#5 (by decide),v,planPath,d.pc,d.running,d.sp,mem,g1,v1,g2,v2,swap,g3,g4,pcfg,ctbl,ce,g5,fp,align,im,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.GossipPeerUp.ARM64
