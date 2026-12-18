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


@[simp] private theorem pathFin63 : (63:Fin 80).val = 63 := rfl
@[simp] private theorem pathFin64 : (64:Fin 80).val = 64 := rfl

theorem stepMade (e : CallBoundary b s q) (d : Live s t (b+252))
    (mem : t.mem = m) (st : Stable (Rest s q) (spilled s) m)
    (retVal : Memory.read64 m (frame s+48) = allocated q)  :
    ∃ v, Part b s q madePath t v ∧ Live s v (if allocated q = 0 then (b+264) else (b+260)) ∧
      v.mem = m ∧ v.readReg64 .x4 = allocated q := by
  have im := loaded e (allChanges st)
  have fp := d.fp
  have align := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have grant48 := (grantStack e st 48 (by decide)).1
  simp [word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at grant48 retVal fp align im
  let v := roll b t madePath
  have test : Located b t madePath ∧ trace b t madePath = madePath.map (event b s q) ∧
      v.pc = (if allocated q = 0 then (b+264) else (b+260)) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = m ∧ v.readReg64 .x4 = allocated q := by
    by_cases hz : allocated q = 0#64 <;> simp [v,madePath,d.pc,d.running,d.sp,mem,grant48,retVal,fp,align,im,hz,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · rw [← d.env]; by_cases hz : allocated q = 0#64 <;> simp [ambient,v,madePath,d.pc,d.running,d.sp,mem,grant48,retVal,fp,align,im,hz,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    rw [← d.regs i hi ha hb hc]; by_cases hz : allocated q = 0#64 <;> simp [ha,hb,hc,ne 4#5 (by decide),v,madePath,d.pc,d.running,d.sp,mem,grant48,retVal,fp,align,im,hz,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.QOpened.ARM64
