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


@[simp] private theorem pathFin66 : (66:Fin 111).val = 66 := rfl
@[simp] private theorem pathFin67 : (67:Fin 111).val = 67 := rfl
@[simp] private theorem pathFin68 : (68:Fin 111).val = 68 := rfl
@[simp] private theorem pathFin69 : (69:Fin 111).val = 69 := rfl
@[simp] private theorem pathFin70 : (70:Fin 111).val = 70 := rfl
@[simp] private theorem pathFin71 : (71:Fin 111).val = 71 := rfl
@[simp] private theorem pathFin72 : (72:Fin 111).val = 72 := rfl
@[simp] private theorem pathFin73 : (73:Fin 111).val = 73 := rfl
@[simp] private theorem pathFin74 : (74:Fin 111).val = 74 := rfl

theorem stepFields (e : CallBoundary b s q) (d : Live s t (b+264))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m)
    (loc0 : Stable (localBytes s) n m) (h0 : t.readReg64 .x0 = ptr s) (h3 : t.readReg64 .x3 = ptr s+slot q) (h4 : t.readReg64 .x4 = conn q) :
    ∃ v, Part b s q fieldsPath t v ∧ Live s v (b+300) ∧
      v.mem = (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 m (frame s+72) (Memory.read64 n (ptr s+conn q+1520))) (frame s+160) (Memory.read64 n (ptr s+conn q+1528))) (frame s+168) (Memory.read64 n (ptr s+conn q+1544))) (frame s+176) (Memory.read64 n (ptr s+conn q+1464))) ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x3 = ptr s+slot q := by
  have im := loaded e (allChanges st)
  have fp := d.fp
  have align := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have g1 := (allChanges st).2.1 _ _ ((connAccess e 1520 (by decide)).1)
  have val1 := loc0.read64 (fun j hj g => e.stackApart _ g (connWithin (s:=s) e.valid 1520 (by decide) ⟨⟨j,hj⟩,rfl⟩))
  have g2 := ((allChanges st).2.2.1 _ _).trans ((e.stack 72 (by decide)).2)
  have st1 := st.word (p:=frame s+72) (v:=Memory.read64 n (ptr s+conn q+1520)) (fun _ h => .inl (by have key : frame s+72 = frame s+48+word 24 := (by unfold word; bv_omega); rw [key] at h; exact subrange 24 (by decide) h))
  have im2 := loaded e (allChanges st1)
  have loc1 := loc0.word (p:=frame s+72) (v:=Memory.read64 n (ptr s+conn q+1520)) (fun _ h => subrange 72 (by decide) h)
  have g3 := (allChanges st1).2.1 _ _ ((connAccess e 1528 (by decide)).1)
  have val3 := loc1.read64 (fun j hj g => e.stackApart _ g (connWithin (s:=s) e.valid 1528 (by decide) ⟨⟨j,hj⟩,rfl⟩))
  have g4 := ((allChanges st1).2.2.1 _ _).trans ((e.stack 160 (by decide)).2)
  have st2 := st1.word (p:=frame s+160) (v:=Memory.read64 n (ptr s+conn q+1528)) (fun _ h => .inl (by have key : frame s+160 = frame s+48+word 112 := (by unfold word; bv_omega); rw [key] at h; exact subrange 112 (by decide) h))
  have im4 := loaded e (allChanges st2)
  have loc2 := loc1.word (p:=frame s+160) (v:=Memory.read64 n (ptr s+conn q+1528)) (fun _ h => subrange 160 (by decide) h)
  have g5 := (allChanges st2).2.1 _ _ ((connAccess e 1544 (by decide)).1)
  have val5 := loc2.read64 (fun j hj g => e.stackApart _ g (connWithin (s:=s) e.valid 1544 (by decide) ⟨⟨j,hj⟩,rfl⟩))
  have g6 := ((allChanges st2).2.2.1 _ _).trans ((e.stack 168 (by decide)).2)
  have st3 := st2.word (p:=frame s+168) (v:=Memory.read64 n (ptr s+conn q+1544)) (fun _ h => .inl (by have key : frame s+168 = frame s+48+word 120 := (by unfold word; bv_omega); rw [key] at h; exact subrange 120 (by decide) h))
  have im6 := loaded e (allChanges st3)
  have loc3 := loc2.word (p:=frame s+168) (v:=Memory.read64 n (ptr s+conn q+1544)) (fun _ h => subrange 168 (by decide) h)
  have g7 := (allChanges st3).2.1 _ _ ((connAccess e 1464 (by decide)).1)
  have val7 := loc3.read64 (fun j hj g => e.stackApart _ g (connWithin (s:=s) e.valid 1464 (by decide) ⟨⟨j,hj⟩,rfl⟩))
  have g8 := ((allChanges st3).2.2.1 _ _).trans ((e.stack 176 (by decide)).2)
  have st4 := st3.word (p:=frame s+176) (v:=Memory.read64 n (ptr s+conn q+1464)) (fun _ h => .inl (by have key : frame s+176 = frame s+48+word 128 := (by unfold word; bv_omega); rw [key] at h; exact subrange 128 (by decide) h))
  have im8 := loaded e (allChanges st4)
  have loc4 := loc3.word (p:=frame s+176) (v:=Memory.read64 n (ptr s+conn q+1464)) (fun _ h => subrange 176 (by decide) h)
  have swap := show conn q + ptr s = ptr s + conn q from BitVec.add_comm _ _
  simp [word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at g1 val1 g2 im2 g3 val3 g4 im4 g5 val5 g6 im6 g7 val7 g8 im8 swap fp align im h0 h3 h4
  let v := roll b t fieldsPath
  have test : Located b t fieldsPath ∧ trace b t fieldsPath = fieldsPath.map (event b s q) ∧
      v.pc = (b+300) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 m (frame s+72) (Memory.read64 n (ptr s+conn q+1520))) (frame s+160) (Memory.read64 n (ptr s+conn q+1528))) (frame s+168) (Memory.read64 n (ptr s+conn q+1544))) (frame s+176) (Memory.read64 n (ptr s+conn q+1464))) ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x3 = ptr s+slot q := by
    simp [v,fieldsPath,d.pc,d.running,d.sp,mem,g1,val1,g2,im2,g3,val3,g4,im4,g5,val5,g6,im6,g7,val7,g8,im8,swap,fp,align,im,h0,h3,h4,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · rw [← d.env]; simp [ambient,v,fieldsPath,d.pc,d.running,d.sp,mem,g1,val1,g2,im2,g3,val3,g4,im4,g5,val5,g6,im6,g7,val7,g8,im8,swap,fp,align,im,h0,h3,h4,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    rw [← d.regs i hi ha hb hc]; simp [ha,hb,hc,ne 4#5 (by decide),ne 5#5 (by decide),v,fieldsPath,d.pc,d.running,d.sp,mem,g1,val1,g2,im2,g3,val3,g4,im4,g5,val5,g6,im6,g7,val7,g8,im8,swap,fp,align,im,h0,h3,h4,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.StreamOpen.ARM64
