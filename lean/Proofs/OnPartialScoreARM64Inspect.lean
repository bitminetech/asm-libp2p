import Proofs.OnPartialScoreARM64Start
namespace Libp2p.OnPartialScore.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

theorem inspectTopic (e : CallBoundary b s q) (d : Live s t (b+88)) (mem : t.mem = located s q) :
    ∃ u, Part b s q (inspectPath) t u ∧ Live s u (if topic q = 18446744073709551615#64 then b+148 else b+104) ∧ u.mem = located s q := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have st := restStack (locationSafe s q) q
  have im := loaded e (allChanges st)
  have g48 := (grantStack e st 48 (by decide)).1
  have value : Memory.read64 (located s q) (frame s+48) = topic q := readWordWrite _ _ _
  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im value g48
  let path := inspectPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (if topic q = 18446744073709551615#64 then b+148 else b+104) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = located s q := by
    by_cases hz : topic q = 18446744073709551615#64 <;> simp [path,inspectPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,value,g48,OnStreamClose.ARM64.compare_z,hz]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (inspectPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    by_cases hz : topic q = 18446744073709551615#64 <;> simp [ambient,path,inspectPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,value,g48,OnStreamClose.ARM64.compare_z,hz]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    by_cases hz : topic q = 18446744073709551615#64 <;> simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),
      path,inspectPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,value,g48,OnStreamClose.ARM64.compare_z,hz]

theorem scoreBuffer (e : CallBoundary b s q) (d : Live s t (b+104)) (mem : t.mem = located s q) :
    ∃ u, Part b s q (preparePath) t u ∧ Live s u (if q.decision = 1#64 then b+136 else b+144) ∧ u.mem = prepared s q ∧ ptr u = ptr s ∧ arg u = frame s+40 := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have st := restStack (locationSafe s q) q
  have im := loaded e (allChanges st)
  have g16 := (grantStack e st 16 (by decide)).1
  have g24 := (grantStack e st 24 (by decide)).1
  have g56 := (grantStack e st 56 (by decide)).2
  have state := keep16 e st
  have src := keep24 e st
  have control := decisionValue e (scratchWrites (locationSafe s q))
  have im1 := loaded e (allChanges (restStack (preparedSafe s q) q))
  have gr := (allChanges st).2.1 _ _ e.decisionR
  simp [prepared,State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im g16 g24 g56 state src control im1 gr
  let path := preparePath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (if q.decision = 1#64 then b+136 else b+144) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = prepared s q ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = frame s+40 := by
    by_cases hz : q.decision = 1#64 <;> simp [path,preparePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,g16,g24,g56,state,src,control,im1,gr,OnStreamClose.ARM64.compare_z,prepared,hz]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (preparePath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    by_cases hz : q.decision = 1#64 <;> simp [ambient,path,preparePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,g16,g24,g56,state,src,control,im1,gr,OnStreamClose.ARM64.compare_z,prepared,hz]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    by_cases hz : q.decision = 1#64 <;> simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),
      path,preparePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,g16,g24,g56,state,src,control,im1,gr,OnStreamClose.ARM64.compare_z,prepared,hz]


end Libp2p.OnPartialScore.ARM64
