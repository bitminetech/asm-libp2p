import Proofs.OnAcceptedARM64Action
namespace Libp2p.OnAccepted.ARM64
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



theorem sendRefuse (e : CallBoundary b s q) (d : Live s t (b+84)) (mem : t.mem = allocated b s q)
    (h : Stable (Rest s q) (ins s) (allocated b s q)) (fits : 24 ≤ room q)
    (r2 : t.readReg64 .x2 = out s) (r4 : t.readReg64 .x4 = word q.count) (r5 : t.readReg64 .x5 = cursor (out s) q) (r7 : t.readReg64 .x7 = q.token) :
    ∃ u, Part b s q (refusePath) t u ∧ Live s u (b+224) ∧ u.mem = refuse Memory.write64 (out s) q (allocated b s q) := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have size := (actionBounds e.valid).1
  have im := loaded e (allChanges h)
  have w0 := ((allChanges h).2.2.1 _ _).trans (rights e 0 (by omega))
  have h0 := publishWord e h 0 (by omega) 24
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at h0
  have w1 := ((allChanges h).2.2.1 _ _).trans (rights e 8 (by omega))
  have h1 := publishWord e h0 8 (by omega) 3
  have i1 := loaded e (allChanges h1)
  have w2 := ((allChanges h1).2.2.1 _ _).trans (rights e 16 (by omega))
  have h2 := publishWord e h1 16 (by omega) q.token
  have i2 := loaded e (allChanges h2)
  have wc := ((allChanges h2).2.2.1 _ _).trans (e.actions 16 (by omega)).2
  have endImage := loaded e (allChanges (refuseSafe e h fits))

  simp [refuse,State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im r2 r4 r5 r7 w0 w1 i1 w2 i2 wc endImage
  let path := refusePath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+224) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = refuse Memory.write64 (out s) q (allocated b s q) := by
    simp [path,refusePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r2,r4,r5,r7,w0,w1,i1,w2,i2,wc,endImage,refuse]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (refusePath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,refusePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r2,r4,r5,r7,w0,w1,i1,w2,i2,wc,endImage,refuse]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),
      path,refusePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r2,r4,r5,r7,w0,w1,i1,w2,i2,wc,endImage,refuse]


end Libp2p.OnAccepted.ARM64
