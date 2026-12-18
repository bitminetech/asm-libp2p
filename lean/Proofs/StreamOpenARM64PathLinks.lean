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


@[simp] private theorem pathFin75 : (75:Fin 111).val = 75 := rfl
@[simp] private theorem pathFin76 : (76:Fin 111).val = 76 := rfl
@[simp] private theorem pathFin77 : (77:Fin 111).val = 77 := rfl
@[simp] private theorem pathFin78 : (78:Fin 111).val = 78 := rfl
@[simp] private theorem pathFin79 : (79:Fin 111).val = 79 := rfl
@[simp] private theorem pathFin80 : (80:Fin 111).val = 80 := rfl
@[simp] private theorem pathFin81 : (81:Fin 111).val = 81 := rfl
@[simp] private theorem pathFin82 : (82:Fin 111).val = 82 := rfl
@[simp] private theorem pathFin83 : (83:Fin 111).val = 83 := rfl
@[simp] private theorem pathFin84 : (84:Fin 111).val = 84 := rfl
@[simp] private theorem pathFin85 : (85:Fin 111).val = 85 := rfl
@[simp] private theorem pathFin86 : (86:Fin 111).val = 86 := rfl
@[simp] private theorem pathFin87 : (87:Fin 111).val = 87 := rfl
@[simp] private theorem pathFin88 : (88:Fin 111).val = 88 := rfl
@[simp] private theorem pathFin89 : (89:Fin 111).val = 89 := rfl
@[simp] private theorem pathFin90 : (90:Fin 111).val = 90 := rfl
@[simp] private theorem pathFin91 : (91:Fin 111).val = 91 := rfl

theorem stepLinks (e : CallBoundary b s q) (d : Live s t (b+300))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m)
    (nz : slot q ≠ 0) (loc0 : Stable (localBytes s) n m) (h0 : t.readReg64 .x0 = ptr s) (h3 : t.readReg64 .x3 = ptr s+slot q) :
    ∃ v, Part b s q linksPath t v ∧ Live s v (if Memory.read64 n (ptr s+slot q+112) = -1 then (b+388) else (b+368)) ∧
      v.mem = (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 m (frame s+112) (Memory.read64 n (ptr s+slot q+24))) (frame s+120) (Memory.read64 n (ptr s+slot q+96))) (frame s+128) (Memory.read64 n (ptr s+slot q+104))) (frame s+136) ((Memory.read64 n (ptr s+slot q) <<< 32) >>> 32)) (frame s+144) (Memory.read64 n (ptr s+slot q+112))) (frame s+152) (-1)) ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x5 = Memory.read64 n (ptr s+slot q+112) ∧ v.readReg64 .x7 = 0 := by
  have im := loaded e (allChanges st)
  have fp := d.fp
  have align := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have g1 := (allChanges st).2.1 _ _ ((slotAccess e nz 24 (by decide)).1)
  have val1 := loc0.read64 (fun j hj g => e.stackApart _ g (slotWithin (s:=s) e.valid nz 24 (by decide) ⟨⟨j,hj⟩,rfl⟩))
  have g2 := ((allChanges st).2.2.1 _ _).trans ((e.stack 112 (by decide)).2)
  have st1 := st.word (p:=frame s+112) (v:=Memory.read64 n (ptr s+slot q+24)) (fun _ h => .inl (by have key : frame s+112 = frame s+48+word 64 := (by unfold word; bv_omega); rw [key] at h; exact subrange 64 (by decide) h))
  have im2 := loaded e (allChanges st1)
  have loc1 := loc0.word (p:=frame s+112) (v:=Memory.read64 n (ptr s+slot q+24)) (fun _ h => subrange 112 (by decide) h)
  have g3 := (allChanges st1).2.1 _ _ ((slotAccess e nz 96 (by decide)).1)
  have val3 := loc1.read64 (fun j hj g => e.stackApart _ g (slotWithin (s:=s) e.valid nz 96 (by decide) ⟨⟨j,hj⟩,rfl⟩))
  have g4 := ((allChanges st1).2.2.1 _ _).trans ((e.stack 120 (by decide)).2)
  have st2 := st1.word (p:=frame s+120) (v:=Memory.read64 n (ptr s+slot q+96)) (fun _ h => .inl (by have key : frame s+120 = frame s+48+word 72 := (by unfold word; bv_omega); rw [key] at h; exact subrange 72 (by decide) h))
  have im4 := loaded e (allChanges st2)
  have loc2 := loc1.word (p:=frame s+120) (v:=Memory.read64 n (ptr s+slot q+96)) (fun _ h => subrange 120 (by decide) h)
  have g5 := (allChanges st2).2.1 _ _ ((slotAccess e nz 104 (by decide)).1)
  have val5 := loc2.read64 (fun j hj g => e.stackApart _ g (slotWithin (s:=s) e.valid nz 104 (by decide) ⟨⟨j,hj⟩,rfl⟩))
  have g6 := ((allChanges st2).2.2.1 _ _).trans ((e.stack 128 (by decide)).2)
  have st3 := st2.word (p:=frame s+128) (v:=Memory.read64 n (ptr s+slot q+104)) (fun _ h => .inl (by have key : frame s+128 = frame s+48+word 80 := (by unfold word; bv_omega); rw [key] at h; exact subrange 80 (by decide) h))
  have im6 := loaded e (allChanges st3)
  have loc3 := loc2.word (p:=frame s+128) (v:=Memory.read64 n (ptr s+slot q+104)) (fun _ h => subrange 128 (by decide) h)
  have g7 := (allChanges st3).2.1 _ _ ((slotAccess e nz 0 (by decide)).1)
  have val7 := loc3.read64 (fun j hj g => e.stackApart _ g (slotWithin (s:=s) e.valid nz 0 (by decide) ⟨⟨j,hj⟩,rfl⟩))
  have g8 := ((allChanges st3).2.2.1 _ _).trans ((e.stack 136 (by decide)).2)
  have st4 := st3.word (p:=frame s+136) (v:=(Memory.read64 n (ptr s+slot q) <<< 32) >>> 32) (fun _ h => .inl (by have key : frame s+136 = frame s+48+word 88 := (by unfold word; bv_omega); rw [key] at h; exact subrange 88 (by decide) h))
  have im8 := loaded e (allChanges st4)
  have loc4 := loc3.word (p:=frame s+136) (v:=(Memory.read64 n (ptr s+slot q) <<< 32) >>> 32) (fun _ h => subrange 136 (by decide) h)
  have g9 := (allChanges st4).2.1 _ _ ((slotAccess e nz 112 (by decide)).1)
  have val9 := loc4.read64 (fun j hj g => e.stackApart _ g (slotWithin (s:=s) e.valid nz 112 (by decide) ⟨⟨j,hj⟩,rfl⟩))
  have g10 := ((allChanges st4).2.2.1 _ _).trans ((e.stack 144 (by decide)).2)
  have st5 := st4.word (p:=frame s+144) (v:=Memory.read64 n (ptr s+slot q+112)) (fun _ h => .inl (by have key : frame s+144 = frame s+48+word 96 := (by unfold word; bv_omega); rw [key] at h; exact subrange 96 (by decide) h))
  have im10 := loaded e (allChanges st5)
  have loc5 := loc4.word (p:=frame s+144) (v:=Memory.read64 n (ptr s+slot q+112)) (fun _ h => subrange 144 (by decide) h)
  have g11 := ((allChanges st5).2.2.1 _ _).trans ((e.stack 152 (by decide)).2)
  have st6 := st5.word (p:=frame s+152) (v:=-1) (fun _ h => .inl (by have key : frame s+152 = frame s+48+word 104 := (by unfold word; bv_omega); rw [key] at h; exact subrange 104 (by decide) h))
  have im11 := loaded e (allChanges st6)
  have loc6 := loc5.word (p:=frame s+152) (v:=-1) (fun _ h => subrange 152 (by decide) h)
  simp [word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at g1 val1 g2 im2 g3 val3 g4 im4 g5 val5 g6 im6 g7 val7 g8 im8 g9 val9 g10 im10 g11 im11 fp align im h0 h3
  let v := roll b t linksPath
  have test : Located b t linksPath ∧ trace b t linksPath = linksPath.map (event b s q) ∧
      v.pc = (if Memory.read64 n (ptr s+slot q+112) = -1 then (b+388) else (b+368)) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 m (frame s+112) (Memory.read64 n (ptr s+slot q+24))) (frame s+120) (Memory.read64 n (ptr s+slot q+96))) (frame s+128) (Memory.read64 n (ptr s+slot q+104))) (frame s+136) ((Memory.read64 n (ptr s+slot q) <<< 32) >>> 32)) (frame s+144) (Memory.read64 n (ptr s+slot q+112))) (frame s+152) (-1)) ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x5 = Memory.read64 n (ptr s+slot q+112) ∧ v.readReg64 .x7 = 0 := by
    by_cases hz : Memory.read64 n (ptr s+slot q+112) = 18446744073709551615#64 <;> simp [ptr,HeapFree.ARM64.ptr,State.readReg64,RegFile.read] at hz <;> (try simp only [hz] at im10 g11 im11) <;> simp [v,linksPath,d.pc,d.running,d.sp,mem,g1,val1,g2,im2,g3,val3,g4,im4,g5,val5,g6,im6,g7,val7,g8,im8,g9,val9,g10,im10,g11,im11,fp,align,im,h0,h3,hz,OnStreamClose.ARM64.compare_z,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · rw [← d.env]; by_cases hz : Memory.read64 n (ptr s+slot q+112) = 18446744073709551615#64 <;> simp [ptr,HeapFree.ARM64.ptr,State.readReg64,RegFile.read] at hz <;> (try simp only [hz] at im10 g11 im11) <;> simp [ambient,v,linksPath,d.pc,d.running,d.sp,mem,g1,val1,g2,im2,g3,val3,g4,im4,g5,val5,g6,im6,g7,val7,g8,im8,g9,val9,g10,im10,g11,im11,fp,align,im,h0,h3,hz,OnStreamClose.ARM64.compare_z,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    rw [← d.regs i hi ha hb hc]; by_cases hz : Memory.read64 n (ptr s+slot q+112) = 18446744073709551615#64 <;> simp [ptr,HeapFree.ARM64.ptr,State.readReg64,RegFile.read] at hz <;> (try simp only [hz] at im10 g11 im11) <;> simp [ha,hb,hc,ne 5#5 (by decide),ne 6#5 (by decide),ne 7#5 (by decide),v,linksPath,d.pc,d.running,d.sp,mem,g1,val1,g2,im2,g3,val3,g4,im4,g5,val5,g6,im6,g7,val7,g8,im8,g9,val9,g10,im10,g11,im11,fp,align,im,h0,h3,hz,OnStreamClose.ARM64.compare_z,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.StreamOpen.ARM64
