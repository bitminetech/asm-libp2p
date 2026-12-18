import Proofs.OnOpenStreamARM64Ranges
namespace Libp2p.OnOpenStream.ARM64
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

private theorem connExpr (q : Request) :
    BitVec.ofNat 64 q.stream.table.connections + BitVec.ofNat 64 q.stream.table.owner * 1680#64 = conn q := by
  simp [conn,StreamOpen.conn,StreamOpen.create,StreamNew.conn,StreamNew.word,BitVec.ofNat_add,BitVec.ofNat_mul]

theorem stepInspect (e : CallBoundary b s q) (d : Live s t (b+48))
    (mem : t.mem = m) (st : Stable (Rest s q) (spilled s) m)
    (nz : peer q ≠ 0)
    (ho : Memory.read64 m (ptr s+peer q+8) = word q.stream.table.owner)
    (ht : Memory.read64 m (ptr s+1296) = word q.stream.table.connections)
    (hcval : Memory.read64 (Memory.write64 m (frame s+48) (conn q)) (ptr s+conn q) = q.connectionHeader) (h4 : t.readReg64 .x4 = peer q) :
    ∃ v, Part b s q inspectPath t v ∧ Live s v (if phase q = 6 then (b+100) else (b+272)) ∧
      v.mem = (Memory.write64 m (frame s+48) (conn q)) ∧ v.readReg64 .x0 = ptr s := by
  have im := loaded e (allChanges st)
  have fp := d.fp
  have align := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have grant16 := (grantStack e st 16 (by decide)).1
  have read16 := keep16 e st
  have hp := (peerRange e.valid nz).2
  have hc := (connRange e.valid nz).2
  have rg0 := (allChanges st).2.1 _ _ (e.stateRights ((peer q).toNat+8) (by omega)).1
  have rg1 := (allChanges st).2.1 _ _ (e.stateRights (1296) (by omega)).1
  have grant48 := (grantStack e st 48 (by decide)).2
  have st1 := packet st (conn q) 8 (by decide)
  have im1 := loaded e (allChanges st1)
  have rg2 := (allChanges st1).2.1 _ _ (e.stateRights ((conn q).toNat) (by omega)).1
  have swap := BitVec.add_comm (peer q) (ptr s)
  have swap2 := BitVec.add_comm (conn q) (ptr s)
  simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,← BitVec.add_assoc] at rg0
  simp only [word,BitVec.ofNat_toNat] at rg2
  simp [word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at grant16 read16 rg0 rg1 grant48 im1 rg2 swap swap2 ho ht hcval fp align im h4
  let v := roll b t inspectPath
  have test : Located b t inspectPath ∧ trace b t inspectPath = inspectPath.map (event b s q) ∧
      v.pc = (if phase q = 6 then (b+100) else (b+272)) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = (Memory.write64 m (frame s+48) (conn q)) ∧ v.readReg64 .x0 = ptr s := by
    by_cases eq : q.connectionHeader >>> 32 = 6#64 <;> simp [v,inspectPath,d.pc,d.running,d.sp,mem,grant16,read16,rg0,rg1,grant48,im1,rg2,swap,swap2,ho,ht,hcval,fp,align,im,h4,compare_z,eq,phase,connExpr,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · rw [← d.env]; by_cases eq : q.connectionHeader >>> 32 = 6#64 <;> simp [ambient,v,inspectPath,d.pc,d.running,d.sp,mem,grant16,read16,rg0,rg1,grant48,im1,rg2,swap,swap2,ho,ht,hcval,fp,align,im,h4,compare_z,eq,phase,connExpr,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    rw [← d.regs i hi ha hb hc]; by_cases eq : q.connectionHeader >>> 32 = 6#64 <;> simp [ha,hb,hc,ne 0#5 (by decide),ne 4#5 (by decide),ne 5#5 (by decide),ne 6#5 (by decide),v,inspectPath,d.pc,d.running,d.sp,mem,grant16,read16,rg0,rg1,grant48,im1,rg2,swap,swap2,ho,ht,hcval,fp,align,im,h4,compare_z,eq,phase,connExpr,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.OnOpenStream.ARM64
