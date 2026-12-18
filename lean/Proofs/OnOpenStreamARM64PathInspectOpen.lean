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


@[simp] private theorem pathFin66 : (66:Fin 90).val = 66 := rfl
@[simp] private theorem pathFin67 : (67:Fin 90).val = 67 := rfl

theorem stepInspectOpen (e : CallBoundary b s q) (d : Live s t (b+264))
    (mem : t.mem = m) (st : Stable (Rest s q) (spilled s) m)
    (retVal : Memory.read64 m (frame s+112) = opened q)  :
    ∃ v, Part b s q inspectOpenPath t v ∧ Live s v (if opened q = 0 then (b+272) else (b+348)) ∧
      v.mem = m ∧ v.readReg64 .x3 = opened q := by
  have im := loaded e (allChanges st)
  have fp := d.fp
  have align := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have g := (grantStack e st 112 (by decide)).1
  simp [word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at g retVal fp align im
  let v := roll b t inspectOpenPath
  have test : Located b t inspectOpenPath ∧ trace b t inspectOpenPath = inspectOpenPath.map (event b s q) ∧
      v.pc = (if opened q = 0 then (b+272) else (b+348)) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = m ∧ v.readReg64 .x3 = opened q := by
    by_cases hz : opened q = 0#64 <;> simp [v,inspectOpenPath,d.pc,d.running,d.sp,mem,g,retVal,fp,align,im,hz,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · rw [← d.env]; by_cases hz : opened q = 0#64 <;> simp [ambient,v,inspectOpenPath,d.pc,d.running,d.sp,mem,g,retVal,fp,align,im,hz,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    rw [← d.regs i hi ha hb hc]; by_cases hz : opened q = 0#64 <;> simp [ha,hb,hc,ne 3#5 (by decide),v,inspectOpenPath,d.pc,d.running,d.sp,mem,g,retVal,fp,align,im,hz,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.OnOpenStream.ARM64
