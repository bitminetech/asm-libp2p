import Proofs.GSIDontWantARM64Threshold
namespace Libp2p.GSIDontWant.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

variable {cur cell count : Word} {x : Entry} {n : Nat}
theorem readMember (e : CallBoundary b s q) (d : Live s t (b+112)) (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m) (p : ptr t = ptr s) (src : arg t = arg s) (num : t.readReg64 .x2 = count) (ix : t.readReg64 .x3 = cur) (loc : t.readReg64 .x4 = cell) (h : RowAt b s q cur cell x n m) (fl : t.readReg64 .x7 = x.packet.push.flags) :
    ∃ u, Part b s cur cell (memberPath) t u ∧ Live s u (if GSIDontWant.sub x = 3 then b+132 else b+196) ∧ u.mem = m ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.readReg64 .x2 = count ∧ u.readReg64 .x3 = cur ∧ u.readReg64 .x4 = cell ∧ u.readReg64 .x7 = x.packet.push.flags ∧ u.readReg64 .x6 = x.membership := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := loaded e (allChanges st)
  have gr := (allChanges st).2.1 _ _ (h.memberR)
  have val := h.fields.2.2.2

  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im p src num ix loc gr val fl
  let path := memberPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s cur cell) ∧
      (roll b t path).pc = (if GSIDontWant.sub x = 3 then b+132 else b+196) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = m ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .x2 = count ∧ (roll b t path).readReg64 .x3 = cur ∧ (roll b t path).readReg64 .x4 = cell ∧ (roll b t path).readReg64 .x7 = x.packet.push.flags ∧ (roll b t path).readReg64 .x6 = x.membership := by
    by_cases hz : GSIDontWant.sub x = 3#64 <;> simp only [GSIDontWant.sub,show (3 : Word) = 3#64 from rfl] at hz <;> simp [path,memberPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,p,src,num,ix,loc,gr,val,fl,hz,OnStreamClose.ARM64.compare_z,show x.packet.push.outbound + 1#64 = 0#64 ↔ x.packet.push.outbound = 18446744073709551615#64 from GsReady.sentinel _,GSIDontWant.sub]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (memberPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    by_cases hz : GSIDontWant.sub x = 3#64 <;> simp only [GSIDontWant.sub,show (3 : Word) = 3#64 from rfl] at hz <;> simp [ambient,path,memberPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,p,src,num,ix,loc,gr,val,fl,hz,OnStreamClose.ARM64.compare_z,show x.packet.push.outbound + 1#64 = 0#64 ↔ x.packet.push.outbound = 18446744073709551615#64 from GsReady.sentinel _,GSIDontWant.sub]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    by_cases hz : GSIDontWant.sub x = 3#64 <;> simp only [GSIDontWant.sub,show (3 : Word) = 3#64 from rfl] at hz <;> simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),
      path,memberPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,p,src,num,ix,loc,gr,val,fl,hz,OnStreamClose.ARM64.compare_z,show x.packet.push.outbound + 1#64 = 0#64 ↔ x.packet.push.outbound = 18446744073709551615#64 from GsReady.sentinel _,GSIDontWant.sub]


end Libp2p.GSIDontWant.ARM64
