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


@[simp] private theorem pathFin92 : (92:Fin 111).val = 92 := rfl
@[simp] private theorem pathFin93 : (93:Fin 111).val = 93 := rfl
@[simp] private theorem pathFin94 : (94:Fin 111).val = 94 := rfl
@[simp] private theorem pathFin95 : (95:Fin 111).val = 95 := rfl
@[simp] private theorem pathFin96 : (96:Fin 111).val = 96 := rfl

theorem stepSuccessor (e : CallBoundary b s q) (d : Live s t (b+368))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m)
    (loc0 : Stable (localBytes s) n m) (z : Word) (h0 : t.readReg64 .x0 = ptr s) (h5 : t.readReg64 .x5 = z) :
    ∃ v, Part b s q successorPath t v ∧ Live s v (b+388) ∧
      v.mem = m ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x7 = Memory.read64 n (ptr s+1312) + z * 368 + 120 := by
  have im := loaded e (allChanges st)
  have fp := d.fp
  have align := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have g1 := (allChanges st).2.1 _ _ ((e.stateRights 1312 (by have := connRange e.valid; omega)).1)
  have val := loc0.read64 (a:=ptr s+1312) (fun j hj g => (e.stackApart _ g) (subrange (n:=8) 1312 (by have := connRange e.valid; omega) ⟨⟨j,hj⟩,rfl⟩))
  simp [word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at g1 val fp align im h0 h5
  let v := roll b t successorPath
  have test : Located b t successorPath ∧ trace b t successorPath = successorPath.map (event b s q) ∧
      v.pc = (b+388) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = m ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x7 = Memory.read64 n (ptr s+1312) + z * 368 + 120 := by
    simp [v,successorPath,d.pc,d.running,d.sp,mem,g1,val,fp,align,im,h0,h5,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · rw [← d.env]; simp [ambient,v,successorPath,d.pc,d.running,d.sp,mem,g1,val,fp,align,im,h0,h5,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    rw [← d.regs i hi ha hb hc]; simp [ha,hb,hc,ne 5#5 (by decide),ne 6#5 (by decide),ne 7#5 (by decide),v,successorPath,d.pc,d.running,d.sp,mem,g1,val,fp,align,im,h0,h5,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.StreamOpen.ARM64
