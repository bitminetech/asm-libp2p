import Proofs.OnDialARM64TCP
namespace Libp2p.OnDial.ARM64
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



def publishPath : List (Fin 81) := [65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75]

theorem runPublish (e : CallBoundary b s q) (d : Live s t (b+260)) (mem : t.mem = configured b s q)
    (h : Stable (Rest s q) (ins s) (configured b s q))
    (r2 : t.readReg64 .x2 = out s) (r3 : t.readReg64 .x3 = handle q) (r4 : t.readReg64 .x4 = word q.count) (r5 : t.readReg64 .x5 = cursor (out s) q) (r1 : t.readReg64 .x1 = arg s) (fits : 56 ≤ room q) :
    ∃ u, Part b s q (publishPath) t u ∧ Live s u (b+312) ∧ u.mem = dial Memory.write64 (out s) q (configured b s q) := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have size := (actionBounds e.valid).1
  have im := loaded e (allChanges h)
  have w0 := ((allChanges h).2.2.1 _ _).trans (rights e 0 (by omega))
  have h0 := publishWord e h 0 (by omega) 56
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at h0
  have w1 := ((allChanges h).2.2.1 _ _).trans (rights e 8 (by omega))
  have h1 := publishWord e h0 8 (by omega) 1
  have i1 := loaded e (allChanges h1)
  have w2 := ((allChanges h1).2.2.1 _ _).trans (rights e 16 (by omega))
  have h2 := publishWord e h1 16 (by omega) (handle q)
  have i2 := loaded e (allChanges h2)
  have g3 := (allChanges h2).2.1 _ _ (e.eventR 24 (by decide))
  have a3 := (eventRead e h2 24 (by decide)).trans e.fields.addr0
  have w3 := ((allChanges h2).2.2.1 _ _).trans (rights e 24 (by omega))
  have h3 := publishWord e h2 24 (by omega) q.addr0
  have g4 := (allChanges h2).2.1 _ _ (e.eventR 32 (by decide))
  have a4 := (eventRead e h2 32 (by decide)).trans e.fields.addr1
  have w4 := ((allChanges h2).2.2.1 _ _).trans (rights e 32 (by omega))
  have h4 := publishWord e h3 32 (by omega) q.addr1
  have i4 := loaded e (allChanges h4)
  have g5 := (allChanges h4).2.1 _ _ (e.eventR 40 (by decide))
  have a5 := (eventRead e h4 40 (by decide)).trans e.fields.addr2
  have w5 := ((allChanges h4).2.2.1 _ _).trans (rights e 40 (by omega))
  have h5 := publishWord e h4 40 (by omega) q.addr2
  have g6 := (allChanges h4).2.1 _ _ (e.eventR 48 (by decide))
  have a6 := (eventRead e h4 48 (by decide)).trans e.fields.addr3
  have w6 := ((allChanges h4).2.2.1 _ _).trans (rights e 48 (by omega))
  have h6 := publishWord e h5 48 (by omega) q.addr3
  have i6 := loaded e (allChanges h6)
  have wc := ((allChanges h6).2.2.1 _ _).trans ((e.actions 16 (by omega)).2)
  have last := loaded e (allChanges (dialSafe e h fits))

  simp [BitVec.add_assoc,State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im r1 r2 r3 r4 r5 w0 w1 i1 w2 i2 g3 a3 w3 g4 a4 w4 i4 g5 a5 w5 g6 a6 w6 i6 wc last
  let path := publishPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+312) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = dial Memory.write64 (out s) q (configured b s q) := by
    simp [path,publishPath,Located,trace,event,eventAt,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r1,r2,r3,r4,r5,w0,w1,i1,w2,i2,g3,a3,w3,g4,a4,w4,i4,g5,a5,w5,g6,a6,w6,i6,wc,last,dial,BitVec.add_assoc]
    exact last
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part AtIndex
    rw [← show trace b t (publishPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,publishPath,Located,trace,event,eventAt,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r1,r2,r3,r4,r5,w0,w1,i1,w2,i2,g3,a3,w3,g4,a4,w4,i4,g5,a5,w5,g6,a6,w6,i6,wc,last,dial,BitVec.add_assoc]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide),keepReg i hi 14#5 (by decide),keepReg i hi 15#5 (by decide),
      path,publishPath,Located,trace,event,eventAt,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r1,r2,r3,r4,r5,w0,w1,i1,w2,i2,g3,a3,w3,g4,a4,w4,i4,g5,a5,w5,g6,a6,w6,i6,wc,last,dial,BitVec.add_assoc]


end Libp2p.OnDial.ARM64
