import Proofs.QOpenedARM64Ranges
namespace Libp2p.QOpened.ARM64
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


private theorem compare_z (a b : BitVec 64) : (VarintLength.ARM64.compareFlags a b).z = (a == b) := by
  have result : (AddWithCarry64 a (~~~b) true).1 = a - b := by
    change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
    rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
    change 1#64 + (~~~b + a) = _
    rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
      BitVec.add_comm, ← BitVec.sub_eq_add_neg]
  change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  rw [result]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]


theorem stepMatchConn (e : CallBoundary b s q) (d : Live s t (b+124))
    (mem : t.mem = m) (st : Stable (Rest s q) (spilled s) m)
    (nz : localSlot q ≠ 0) (val : Memory.read64 m (ptr s+ownerOffset q+1664) = q.transport) (h0 : t.readReg64 .x0 = ptr s) (h4 : t.readReg64 .x4 = ptr s+ownerOffset q) :
    ∃ v, Part b s q matchConnPath t v ∧ Live s v (if q.transport = q.connection then (b+144) else (b+264)) ∧
      v.mem = m ∧ v.readReg64 .x0 = ptr s := by
  have im := loaded e (allChanges st)
  have fp := d.fp
  have align := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have grant24 := (grantStack e st 24 (by decide)).1
  have read24 := keep24 e st
  have eventR := (allChanges st).2.1 _ _ (e.inputR 24 (by decide))
  have eventVal := (headerRead e st 24 (by decide)).trans e.fields.connection
  have hc := (ownerRange e.valid nz).2
  have rg0 := (allChanges st).2.1 _ _ (e.stateRights ((ownerOffset q).toNat+1664) (by omega)).1
  simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,← BitVec.add_assoc] at rg0
  simp [word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at grant24 read24 eventR eventVal rg0 val fp align im h0 h4
  let v := roll b t matchConnPath
  have test : Located b t matchConnPath ∧ trace b t matchConnPath = matchConnPath.map (event b s q) ∧
      v.pc = (if q.transport = q.connection then (b+144) else (b+264)) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = m ∧ v.readReg64 .x0 = ptr s := by
    by_cases eq : q.transport = q.connection <;> simp [v,matchConnPath,d.pc,d.running,d.sp,mem,grant24,read24,eventR,eventVal,rg0,val,fp,align,im,h0,h4,eq,compare_z,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · rw [← d.env]; by_cases eq : q.transport = q.connection <;> simp [ambient,v,matchConnPath,d.pc,d.running,d.sp,mem,grant24,read24,eventR,eventVal,rg0,val,fp,align,im,h0,h4,eq,compare_z,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    rw [← d.regs i hi ha hb hc]; by_cases eq : q.transport = q.connection <;> simp [ha,hb,hc,ne 1#5 (by decide),ne 5#5 (by decide),ne 6#5 (by decide),v,matchConnPath,d.pc,d.running,d.sp,mem,grant24,read24,eventR,eventVal,rg0,val,fp,align,im,h0,h4,eq,compare_z,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.QOpened.ARM64
