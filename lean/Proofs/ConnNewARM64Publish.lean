import Proofs.ConnNewARM64Receive
namespace Libp2p.ConnNew.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)
theorem publishRow (e : CallBoundary b s q) (d : Live s t (b+152))
    (mem : t.mem = m) (nz : slot q ≠ 0) (args : Args s t q)
    (st : Stable (Rest s q) (saved s) m)
    (hs : m.read64 (ptr s+704) = q.handshake) (live : m.read64 (ptr s+1584) = q.live) :
    ∃ u, Part b s q (publishPath) t u ∧ Live s u (b+208) ∧ u.mem = publish Memory.write64 (ptr s) q m ∧
      Stable (Rest s q) (saved s) (publish Memory.write64 (ptr s) q m) := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  obtain ⟨x,y,z⟩ := args
  have a0 := (allChanges st).2.1 _ _ e.flagsR
  have a8 := (allChanges st).2.1 _ _ e.timeR
  have f := readArg e st 0 (by decide)
  simp [word,e.fields.flags] at f
  have now := (readArg e st 8 (by decide)).trans e.fields.time
  have im0 := loaded e (allChanges st)
  have h0 := st
  have t0 := hs
  have l0 := live
  have g0 := (rowGrant e h0 nz 8 (by decide)).2
  have h1 := rowRest e h0 nz 8 (by decide) q.flags
  have im1 := loaded e (allChanges h1)
  have l1 := (beforeRow e nz 1584 (by decide) 8 (by decide) q.flags).trans l0
  have t1 := (beforeRow e nz 704 (by decide) 8 (by decide) q.flags).trans t0
  have g1 := (rowGrant e h1 nz 16 (by decide)).2
  have h2 := rowRest e h1 nz 16 (by decide) (-1)
  have im2 := loaded e (allChanges h2)
  have l2 := (beforeRow e nz 1584 (by decide) 16 (by decide) (-1)).trans l1
  have t2 := (beforeRow e nz 704 (by decide) 16 (by decide) (-1)).trans t1
  have g2 := (rowGrant e h2 nz 1520 (by decide)).2
  have h3 := rowRest e h2 nz 1520 (by decide) (-1)
  have im3 := loaded e (allChanges h3)
  have l3 := (beforeRow e nz 1584 (by decide) 1520 (by decide) (-1)).trans l2
  have t3 := (beforeRow e nz 704 (by decide) 1520 (by decide) (-1)).trans t2
  have g3 := (rowGrant e h3 nz 1464 (by decide)).2
  have h4 := rowRest e h3 nz 1464 (by decide) (-1)
  have im4 := loaded e (allChanges h4)
  have l4 := (beforeRow e nz 1584 (by decide) 1464 (by decide) (-1)).trans l3
  have t4 := (beforeRow e nz 704 (by decide) 1464 (by decide) (-1)).trans t3
  have g4 := (rowGrant e h4 nz 1544 (by decide)).2
  have h5 := rowRest e h4 nz 1544 (by decide) (-1)
  have im5 := loaded e (allChanges h5)
  have l5 := (beforeRow e nz 1584 (by decide) 1544 (by decide) (-1)).trans l4
  have t5 := (beforeRow e nz 704 (by decide) 1544 (by decide) (-1)).trans t4
  have g5 := (rowGrant e h5 nz 64 (by decide)).2
  have h6 := rowRest e h5 nz 64 (by decide) (deadline q)
  have im6 := loaded e (allChanges h6)
  have l6 := (beforeRow e nz 1584 (by decide) 64 (by decide) (deadline q)).trans l5
  have r704 := (allChanges h5).2.1 _ _ (e.stateRights 704 (fixed e.valid (by decide))).1
  have r1584 := (allChanges h6).2.1 _ _ (e.stateRights 1584 (fixed e.valid (by decide))).1
  have g6 := ((allChanges h6).2.2.1 _ _).trans (e.stateRights 1584 (fixed e.valid (by decide))).2
  have final : Stable (Rest s q) (saved s) (publish Memory.write64 (ptr s) q m) :=
    h6.word (fun _ h => .inr (.inl (subrange 1584 (fixed e.valid (by decide)) h)))
  simp [State.spAligned,stack,word,deadline,publish,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a x y z a0 a8 f now im0 g0 im1 g1 im2 g2 im3 g3 im4 g4 im5 g5 im6 r704 r1584 g6 t5 l6
  let path := publishPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = b+208 ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = publish Memory.write64 (ptr s) q m ∧
      Stable (Rest s q) (saved s) (publish Memory.write64 (ptr s) q m) := by
    simp [path,publishPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,
      show q.flags &&& 1024#64 = quic q from rfl,
      a,x,y,z,a0,a8,f,now,im0,g0,im1,g1,im2,g2,im3,g3,im4,g4,im5,g5,im6,r704,r1584,g6,t5,l6,publish,deadline,final]
    exact final
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (publishPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,publishPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,
      show q.flags &&& 1024#64 = quic q from rfl,
      a,x,y,z,a0,a8,f,now,im0,g0,im1,g1,im2,g2,im3,g3,im4,g4,im5,g5,im6,r704,r1584,g6,t5,l6,publish,deadline,final]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),
      path,publishPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,
      show q.flags &&& 1024#64 = quic q from rfl,
      a,x,y,z,a0,a8,f,now,im0,g0,im1,g1,im2,g2,im3,g3,im4,g4,im5,g5,im6,r704,r1584,g6,t5,l6,publish,deadline,final]


end Libp2p.ConnNew.ARM64
