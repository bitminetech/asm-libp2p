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


@[simp] private theorem pathFin57 : (57:Fin 65).val = 57 := rfl
@[simp] private theorem pathFin58 : (58:Fin 65).val = 58 := rfl
@[simp] private theorem pathFin59 : (59:Fin 65).val = 59 := rfl
@[simp] private theorem pathFin60 : (60:Fin 65).val = 60 := rfl
@[simp] private theorem pathFin61 : (61:Fin 65).val = 61 := rfl

theorem stepPublish (e : CallBoundary b s q) (d : Live s t (b+228))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s q) m)
    (val : Memory.read64 m (frame s+96) = indexOf q)  :
    ∃ v, Part b s q publishPath t v ∧ Live s v (b+248) ∧
      v.mem = (Memory.write64 m (ptr s+peer q+80) (indexOf q)) := by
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
  have g3 := (allChanges st).2.1 _ _ ((e.stack 96 (by decide)).1)
  have g4 := ((allChanges st).2.2.1 _ _).trans ((peerAccess e 80 (by decide)).2)
  have st1 := st.word (p:=ptr s+peer q+80) (v:=indexOf q) (fun _ h => .inr (.inl (peerWithin (s:=s) e.valid 80 (by decide) h)))
  simp [word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at g1 v1 g2 v2 swap g3 val g4 fp align im
  let v := roll b t publishPath
  have test : Located b t publishPath ∧ trace b t publishPath = publishPath.map (event b s q) ∧
      v.pc = (b+248) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = (Memory.write64 m (ptr s+peer q+80) (indexOf q)) := by
    simp [v,publishPath,d.pc,d.running,d.sp,mem,g1,v1,g2,v2,swap,g3,val,g4,fp,align,im,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · rw [← d.env]; simp [ambient,v,publishPath,d.pc,d.running,d.sp,mem,g1,v1,g2,v2,swap,g3,val,g4,fp,align,im,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    rw [← d.regs i hi ha hb hc]; simp [ha,hb,hc,ne 0#5 (by decide),ne 3#5 (by decide),ne 4#5 (by decide),v,publishPath,d.pc,d.running,d.sp,mem,g1,v1,g2,v2,swap,g3,val,g4,fp,align,im,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.GossipPeerUp.ARM64
