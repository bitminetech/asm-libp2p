import Proofs.StreamOpenARM64Ranges
namespace Libp2p.StreamOpen.ARM64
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



theorem stepConfigure (e : CallBoundary b s q) (d : Live s t (b+108))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m)
    (nz : slot q ≠ 0) (h3 : t.readReg64 .x3 = slot q) :
    ∃ v, Part b s q configurePath t v ∧ Live s v (b+132) ∧
      v.mem = (Memory.write64 (Memory.write64 m (frame s+48) (slot q)) (ptr s+slot q+24) (3)) ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x3 = ptr s+slot q ∧ v.readReg64 .x4 = arg s := by
  have im := loaded e (allChanges st)
  have fp := d.fp
  have align := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have g1 := (allChanges st).2.1 _ _ ((e.stack 16 (by decide)).1)
  have v1 := keep16 e st
  have g2 := (allChanges st).2.1 _ _ ((e.stack 24 (by decide)).1)
  have v2 := keep24 e st
  have g3 := ((allChanges st).2.2.1 _ _).trans ((e.stack 48 (by decide)).2)
  have st1 := st.word (p:=frame s+48) (v:=slot q) (fun _ h => .inl (by have key : frame s+48 = frame s+48+word 0 := (by unfold word; bv_omega); rw [key] at h; exact subrange 0 (by decide) h))
  have im3 := loaded e (allChanges st1)
  have g4 := ((allChanges st1).2.2.1 _ _).trans ((slotAccess e nz 24 (by decide)).2)
  have st2 := st1.word (p:=ptr s+slot q+24) (v:=3) (fun _ h => .inr (.inl (slotWithin (s:=s) e.valid nz 24 (by decide) h)))
  have swap := show slot q + ptr s = ptr s + slot q from BitVec.add_comm _ _
  simp [word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at g1 v1 g2 v2 g3 im3 g4 swap fp align im h3
  let v := roll b t configurePath
  have test : Located b t configurePath ∧ trace b t configurePath = configurePath.map (event b s q) ∧
      v.pc = (b+132) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = (Memory.write64 (Memory.write64 m (frame s+48) (slot q)) (ptr s+slot q+24) (3)) ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x3 = ptr s+slot q ∧ v.readReg64 .x4 = arg s := by
    simp [v,configurePath,d.pc,d.running,d.sp,mem,g1,v1,g2,v2,g3,im3,g4,swap,fp,align,im,h3,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · rw [← d.env]; simp [ambient,v,configurePath,d.pc,d.running,d.sp,mem,g1,v1,g2,v2,g3,im3,g4,swap,fp,align,im,h3,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    rw [← d.regs i hi ha hb hc]; simp [ha,hb,hc,ne 0#5 (by decide),ne 3#5 (by decide),ne 4#5 (by decide),ne 5#5 (by decide),v,configurePath,d.pc,d.running,d.sp,mem,g1,v1,g2,v2,g3,im3,g4,swap,fp,align,im,h3,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.StreamOpen.ARM64
