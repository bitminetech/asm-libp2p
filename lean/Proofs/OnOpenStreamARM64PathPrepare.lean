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

theorem stepPrepare (e : CallBoundary b s q) (d : Live s t (b+100))
    (mem : t.mem = m) (st : Stable (Rest s q) (spilled s) m)
     (h0 : t.readReg64 .x0 = ptr s) :
    ∃ v, Part b s q preparePath t v ∧ Live s v (b-656) ∧
      v.mem = ((Memory.write64 (Memory.write64 (Memory.write64 m (frame s+40) (4)) (frame s+64) (word q.count)) (frame s+80) (word (bytes q)))) ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x1 = frame s+80 ∧ v.readReg64 .x2 = frame s+56 ∧ v.readReg64 .lr = (b+144) := by
  have im := loaded e (allChanges st)
  have fp := d.fp
  have align := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have grant40 := (grantStack e st 40 (by decide)).2
  have st1 := packet st (4) 0 (by decide)
  have im1 := loaded e (allChanges st1)
  have grant24 := (grantStack e st1 24 (by decide)).1
  have read24 := keep24 e st1
  have eventR := (allChanges st1).2.1 _ _ (e.inputR 32 (by omega))
  have eventVal := (headerRead e st1 32 (by omega)).trans e.fields.count
  have grant64 := (grantStack e st1 64 (by decide)).2
  have st2 := packet st1 (word q.count) 24 (by decide)
  have im2 := loaded e (allChanges st2)
  have grant80 := (grantStack e st2 80 (by decide)).2
  have st3 := packet st2 (word (bytes q)) 40 (by decide)
  have im3 := loaded e (allChanges st3)
  simp [bytes,BitVec.ofNat_mul,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at grant40 im1 grant24 read24 eventR eventVal grant64 im2 grant80 im3 fp align im h0
  let v := roll b t preparePath
  have test : Located b t preparePath ∧ trace b t preparePath = preparePath.map (event b s q) ∧
      v.pc = (b-656) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = ((Memory.write64 (Memory.write64 (Memory.write64 m (frame s+40) (4)) (frame s+64) (word q.count)) (frame s+80) (word (bytes q)))) ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x1 = frame s+80 ∧ v.readReg64 .x2 = frame s+56 ∧ v.readReg64 .lr = (b+144) := by
    simp [v,preparePath,d.pc,d.running,d.sp,mem,grant40,im1,grant24,read24,eventR,eventVal,grant64,im2,grant80,im3,fp,align,im,h0,bytes,BitVec.ofNat_mul,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · rw [← d.env]; simp [ambient,v,preparePath,d.pc,d.running,d.sp,mem,grant40,im1,grant24,read24,eventR,eventVal,grant64,im2,grant80,im3,fp,align,im,h0,bytes,BitVec.ofNat_mul,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    rw [← d.regs i hi ha hb hc]; simp [ha,hb,hc,ne 1#5 (by decide),ne 2#5 (by decide),ne 3#5 (by decide),ne 5#5 (by decide),ne 6#5 (by decide),v,preparePath,d.pc,d.running,d.sp,mem,grant40,im1,grant24,read24,eventR,eventVal,grant64,im2,grant80,im3,fp,align,im,h0,bytes,BitVec.ofNat_mul,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.OnOpenStream.ARM64
