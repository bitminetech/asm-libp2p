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


@[simp] private theorem pathFin57 : (57:Fin 111).val = 57 := rfl
@[simp] private theorem pathFin58 : (58:Fin 111).val = 58 := rfl
@[simp] private theorem pathFin59 : (59:Fin 111).val = 59 := rfl
@[simp] private theorem pathFin60 : (60:Fin 111).val = 60 := rfl
@[simp] private theorem pathFin61 : (61:Fin 111).val = 61 := rfl
@[simp] private theorem pathFin62 : (62:Fin 111).val = 62 := rfl
@[simp] private theorem pathFin63 : (63:Fin 111).val = 63 := rfl
@[simp] private theorem pathFin64 : (64:Fin 111).val = 64 := rfl
@[simp] private theorem pathFin65 : (65:Fin 111).val = 65 := rfl

theorem stepCleanup (e : CallBoundary b s q) (d : Live s t (b+212))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m)
    (nz : slot q ≠ 0) (loc0 : Stable (localBytes s) n m) (val : Memory.read64 m (frame s+48) = slot q)  :
    ∃ v, Part b s q cleanupPath t v ∧ Live s v (b+264) ∧
      v.mem = (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 m (frame s+80) (conn q)) (frame s+56) (0)) (frame s+104) (0)) (frame s+64) (Memory.read64 n (ptr s+slot q+288))) (frame s+88) (conn q+1520)) ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x3 = ptr s+slot q ∧ v.readReg64 .x4 = conn q := by
  have im := loaded e (allChanges st)
  have fp := d.fp
  have align := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have g1 := (allChanges st).2.1 _ _ ((e.stack 16 (by decide)).1)
  have v1 := keep16 e st
  have g2 := (allChanges st).2.1 _ _ ((e.stack 48 (by decide)).1)
  have g3 := (allChanges st).2.1 _ _ ((e.stack 24 (by decide)).1)
  have v3 := keep24 e st
  have g4 := (allChanges st).2.1 _ _ (e.inputR 0 (by decide))
  have ve := headerRead e st 0 (by decide)
  simp [word] at ve
  have v4 := ve.trans e.fields.connection
  have g5 := ((allChanges st).2.2.1 _ _).trans ((e.stack 80 (by decide)).2)
  have st1 := st.word (p:=frame s+80) (v:=conn q) (fun _ h => .inl (by have key : frame s+80 = frame s+48+word 32 := (by unfold word; bv_omega); rw [key] at h; exact subrange 32 (by decide) h))
  have im5 := loaded e (allChanges st1)
  have loc1 := loc0.word (p:=frame s+80) (v:=conn q) (fun _ h => subrange 80 (by decide) h)
  have g6 := ((allChanges st1).2.2.1 _ _).trans ((e.stack 56 (by decide)).2)
  have st2 := st1.word (p:=frame s+56) (v:=0) (fun _ h => .inl (by have key : frame s+56 = frame s+48+word 8 := (by unfold word; bv_omega); rw [key] at h; exact subrange 8 (by decide) h))
  have im6 := loaded e (allChanges st2)
  have loc2 := loc1.word (p:=frame s+56) (v:=0) (fun _ h => subrange 56 (by decide) h)
  have g7 := ((allChanges st2).2.2.1 _ _).trans ((e.stack 104 (by decide)).2)
  have st3 := st2.word (p:=frame s+104) (v:=0) (fun _ h => .inl (by have key : frame s+104 = frame s+48+word 56 := (by unfold word; bv_omega); rw [key] at h; exact subrange 56 (by decide) h))
  have im7 := loaded e (allChanges st3)
  have loc3 := loc2.word (p:=frame s+104) (v:=0) (fun _ h => subrange 104 (by decide) h)
  have g8 := (allChanges st3).2.1 _ _ ((slotAccess e nz 288 (by decide)).1)
  have val8 := loc3.read64 (fun j hj g => e.stackApart _ g (slotWithin (s:=s) e.valid nz 288 (by decide) ⟨⟨j,hj⟩,rfl⟩))
  have g9 := ((allChanges st3).2.2.1 _ _).trans ((e.stack 64 (by decide)).2)
  have st4 := st3.word (p:=frame s+64) (v:=Memory.read64 n (ptr s+slot q+288)) (fun _ h => .inl (by have key : frame s+64 = frame s+48+word 16 := (by unfold word; bv_omega); rw [key] at h; exact subrange 16 (by decide) h))
  have im9 := loaded e (allChanges st4)
  have loc4 := loc3.word (p:=frame s+64) (v:=Memory.read64 n (ptr s+slot q+288)) (fun _ h => subrange 64 (by decide) h)
  have g10 := ((allChanges st4).2.2.1 _ _).trans ((e.stack 88 (by decide)).2)
  have st5 := st4.word (p:=frame s+88) (v:=conn q+1520) (fun _ h => .inl (by have key : frame s+88 = frame s+48+word 40 := (by unfold word; bv_omega); rw [key] at h; exact subrange 40 (by decide) h))
  have im10 := loaded e (allChanges st5)
  have loc5 := loc4.word (p:=frame s+88) (v:=conn q+1520) (fun _ h => subrange 88 (by decide) h)
  have swap := show slot q + ptr s = ptr s + slot q from BitVec.add_comm _ _
  simp [word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at g1 v1 g2 g3 v3 g4 v4 g5 im5 g6 im6 g7 im7 g8 val8 g9 im9 g10 im10 swap val fp align im
  let v := roll b t cleanupPath
  have test : Located b t cleanupPath ∧ trace b t cleanupPath = cleanupPath.map (event b s q) ∧
      v.pc = (b+264) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 m (frame s+80) (conn q)) (frame s+56) (0)) (frame s+104) (0)) (frame s+64) (Memory.read64 n (ptr s+slot q+288))) (frame s+88) (conn q+1520)) ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x3 = ptr s+slot q ∧ v.readReg64 .x4 = conn q := by
    simp [v,cleanupPath,d.pc,d.running,d.sp,mem,g1,v1,g2,g3,v3,g4,v4,g5,im5,g6,im6,g7,im7,g8,val8,g9,im9,g10,im10,swap,val,fp,align,im,val,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · rw [← d.env]; simp [ambient,v,cleanupPath,d.pc,d.running,d.sp,mem,g1,v1,g2,g3,v3,g4,v4,g5,im5,g6,im6,g7,im7,g8,val8,g9,im9,g10,im10,swap,val,fp,align,im,val,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    rw [← d.regs i hi ha hb hc]; simp [ha,hb,hc,ne 0#5 (by decide),ne 3#5 (by decide),ne 4#5 (by decide),ne 5#5 (by decide),v,cleanupPath,d.pc,d.running,d.sp,mem,g1,v1,g2,g3,v3,g4,v4,g5,im5,g6,im6,g7,im7,g8,val8,g9,im9,g10,im10,swap,val,fp,align,im,val,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.StreamOpen.ARM64
