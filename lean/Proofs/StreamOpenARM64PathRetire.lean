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


@[simp] private theorem pathFin97 : (97:Fin 111).val = 97 := rfl
@[simp] private theorem pathFin98 : (98:Fin 111).val = 98 := rfl
@[simp] private theorem pathFin99 : (99:Fin 111).val = 99 := rfl

theorem stepRetire (e : CallBoundary b s q) (d : Live s t (b+388))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m)
    (z : Word) (h0 : t.readReg64 .x0 = ptr s) (h7 : t.readReg64 .x7 = z) :
    ∃ v, Part b s q retirePath t v ∧ Live s v (b-912) ∧
      v.mem = (Memory.write64 m (frame s+96) (z)) ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x1 = (frame s+48) ∧ v.readReg64 .lr = (b+400) := by
  have im := loaded e (allChanges st)
  have fp := d.fp
  have align := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have g1 := ((allChanges st).2.2.1 _ _).trans ((e.stack 96 (by decide)).2)
  have st1 := st.word (p:=frame s+96) (v:=z) (fun _ h => .inl (by have key : frame s+96 = frame s+48+word 48 := (by unfold word; bv_omega); rw [key] at h; exact subrange 48 (by decide) h))
  have im1 := loaded e (allChanges st1)
  simp [word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at g1 im1 fp align im h0 h7
  let v := roll b t retirePath
  have test : Located b t retirePath ∧ trace b t retirePath = retirePath.map (event b s q) ∧
      v.pc = (b-912) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = (Memory.write64 m (frame s+96) (z)) ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x1 = (frame s+48) ∧ v.readReg64 .lr = (b+400) := by
    simp [v,retirePath,d.pc,d.running,d.sp,mem,g1,im1,fp,align,im,h0,h7,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · rw [← d.env]; simp [ambient,v,retirePath,d.pc,d.running,d.sp,mem,g1,im1,fp,align,im,h0,h7,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    rw [← d.regs i hi ha hb hc]; simp [ha,hb,hc,ne 1#5 (by decide),v,retirePath,d.pc,d.running,d.sp,mem,g1,im1,fp,align,im,h0,h7,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.StreamOpen.ARM64
