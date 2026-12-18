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



theorem stepMux (e : CallBoundary b s q) (d : Live s t (b+48))
    (mem : t.mem = (initial s q)) (st : Stable (Rest s q) (saved s) (initial s q))
    (nq : ¬quic q) (h0 : t.readReg64 .x0 = ptr s) (h3 : t.readReg64 .x3 = ptr s+conn q) (h4 : t.readReg64 .x4 = q.flags) :
    ∃ v, Part b s q muxPath t v ∧ Live s v (if yamux q then (b+64) else (b+68)) ∧
      v.mem = (initial s q) ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x3 = ptr s+conn q ∧ v.readReg64 .x5 = q.nextId ∧ v.readReg64 .x6 = 1 := by
  have im := loaded e (allChanges st)
  have fp := d.fp
  have align := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have val := initId e nq
  have gr := (allChanges st).2.1 _ _ (connAccess e 1488 (by decide)).1
  simp [word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at val gr fp align im h0 h3 h4
  let v := roll b t muxPath
  have test : Located b t muxPath ∧ trace b t muxPath = muxPath.map (event b s q) ∧
      v.pc = (if yamux q then (b+64) else (b+68)) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = (initial s q) ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x3 = ptr s+conn q ∧ v.readReg64 .x5 = q.nextId ∧ v.readReg64 .x6 = 1 := by
    by_cases hz : q.flags &&& 2#64 = 0#64 <;> simp [v,muxPath,d.pc,d.running,d.sp,mem,val,gr,fp,align,im,h0,h3,h4,hz,yamux,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · rw [← d.env]; by_cases hz : q.flags &&& 2#64 = 0#64 <;> simp [ambient,v,muxPath,d.pc,d.running,d.sp,mem,val,gr,fp,align,im,h0,h3,h4,hz,yamux,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    rw [← d.regs i hi ha hb hc]; by_cases hz : q.flags &&& 2#64 = 0#64 <;> simp [ha,hb,hc,ne 5#5 (by decide),ne 6#5 (by decide),v,muxPath,d.pc,d.running,d.sp,mem,val,gr,fp,align,im,h0,h3,h4,hz,yamux,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.StreamOpen.ARM64
