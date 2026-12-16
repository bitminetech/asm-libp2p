import Proofs.YamuxStreamARM64Memory
namespace Libp2p.YamuxStream.ARM64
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

def Held (s u : State) :=
  u.readReg64 .x29 = frame s ∧ ambient u = ambient {s with sp := frame s} ∧ Kept s u

theorem firstCall (e : CallBoundary b s q) :
    ∃ u, Part b s q firstPath s u ∧ Held s u ∧
      AtCall s u (b-1008) (b+60) (ptr s) (frame s+40) (initial s q) ∧ out u = out s := by
  have a := spAlignedOf s e.stackAlignment
  have d := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have im1 := localImage e (paired s)
  have im2 := localImage e (savedPair s)
  have im3 := localImage e (savedAll s)
  have g0 := (e.stack 0 (by decide)).2
  have g1 := (e.stack 8 (by decide)).2
  have g2 := (paired s).2.2.1 (frame s+16) 8
  have g3 := (paired s).2.2.1 (frame s+24) 8
  have g4 := (savedPair s).2.2.1 (frame s+32) 8
  have w2 := (e.stack 16 (by decide)).2
  have w3 := (e.stack 24 (by decide)).2
  have w4 := (e.stack 32 (by decide)).2
  have l0 := localImage e (pre1 s q)
  have sw0 := (e.stack 64 (by decide)).2
  have gw0 := (savedAll s).2.2.1 (frame s+64) 8
  have l1 := localImage e (pre2 s q)
  have sw1 := (e.stack 40 (by decide)).2
  have gw1 := (pre1 s q).2.2.1 (frame s+40) 8
  have l2 := localImage e (pre3 s q)
  have sw2 := (e.stack 48 (by decide)).2
  have gw2 := (pre2 s q).2.2.1 (frame s+48) 8
  have l3 := localImage e (pre4 s q)
  have sw3 := (e.stack 56 (by decide)).2
  have gw3 := (pre3 s q).2.2.1 (frame s+56) 8

  obtain ⟨lo,hi⟩ := ownerRange e.valid
  have counted := readFixed e ((conn q).toNat+1520) (by omega) (pre1 s q)
  have rights := (e.stateRights ((conn q).toNat+1520) (fixed e.valid (by omega))).1
  have caEq : ptr s+word ((conn q).toNat+1520) = ptr s+conn q+1520 := by
    simp [word,BitVec.ofNat_add,BitVec.add_assoc]
  rw [caEq] at counted rights
  have live := counted.trans e.fields.head
  have ar0 : Memory.read64 (saved s) (arg s) = conn q := by
    refine Eq.trans ((savedAll s).read64 ?_) e.fields.connection
    intro j hj d
    apply (e.separate _ (.inl (.inl d))).2.1
    exact subrange (n:=8) 0 (by decide) (by simpa [word,HeapFree.word] using (show Contains (arg s) 8 _ from ⟨⟨j,hj⟩,rfl⟩))
  have ra0 := (savedAll s).2.1 _ _ e.flagsR
  have ar1 : Memory.read64 (queried s q) (arg s+8) = q.stream.wire := by
    refine Eq.trans ((pre2 s q).read64 ?_) e.fields.id
    intro j hj d
    apply (e.separate _ (.inl (.inl d))).2.1
    exact subrange (n:=8) 8 (by decide) (by simpa [word,HeapFree.word] using (show Contains (arg s+8) 8 _ from ⟨⟨j,hj⟩,rfl⟩))
  have ra1 := (pre2 s q).2.1 _ _ e.timeR
  have ar2 : Memory.read64 (ticket s q) (arg s+16) = q.side := by
    refine Eq.trans ((pre3 s q).read64 ?_) e.fields.side
    intro j hj d
    apply (e.separate _ (.inl (.inl d))).2.1
    exact subrange (n:=8) 16 (by decide) (by simpa [word,HeapFree.word] using (show Contains (arg s+16) 8 _ from ⟨⟨j,hj⟩,rfl⟩))
  have ra2 := (pre3 s q).2.1 _ _ e.localR
  have rr := (pre1 s q).2.1 _ _ rights
  simp [prepared,connected,queried,ticket,saved,pair,frame,ptr,arg,out,word,inputs,Reg.x29,Reg.lr,RegFile.read,State.readReg64,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned] at a d im1 im2 im3 g0 g1 g2 g3 g4 w2 w3 w4 l0 sw0 gw0 l1 sw1 gw1 l2 sw2 gw2 l3 sw3 gw3 ar0 ra0 ar1 ra1 ar2 ra2 live rights rr
  refine ⟨roll b s firstPath,?_,?_,?_,?_⟩
  · have loc : Located b s firstPath := by
      simp [firstPath,Located,scalar,r64,address,State.setPC,State.setMem,State.writeReg64,State.readReg64,
        State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,allowed,e.start,e.running,
        e.code,State.spAligned,a,d,im1,im2,im3,g0,g1,g2,g3,g4,w2,w3,w4,l0,sw0,gw0,l1,sw1,gw1,l2,sw2,gw2,l3,sw3,gw3,ar0,ra0,ar1,ra1,ar2,ra2,live,rights,rr]
    have tr : trace b s firstPath = firstPath.map (event b s q) := by
      simp [ar0,live,ar1,ar2,inputs,pair,saved,Reg.x29,Reg.lr,arg,out,HeapFree.ARM64.arg,trace,firstPath,event,accesses,instructions,PeerRelease.ARM64.accesses,scalar,
        State.setPC,State.writeReg64,State.readReg64,State.setMem,evalAddrMode,
        RegFile.read,RegFile.write,frame,r64,address,word,e.start,MemWidth.bytes,ptr,HeapFree.ARM64.ptr]
      all_goals try (constructor <;> bv_omega)
    unfold Part
    rw [← tr]
    exact loc.run
  · refine ⟨?_,?_,?_⟩
    · rfl
    · rfl
    intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    simp [roll,firstPath,scalar,State.setPC,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,
      Reg.lr,Reg.x29,ha,hb,hc,ne 1#5 (by decide),ne 3#5 (by decide),ne 4#5 (by decide)]
  · constructor <;> simp [roll,firstPath,scalar,State.setPC,State.writeReg64,State.setMem,RegFile.write,
      address,r64,initial,prepared,connected,queried,ticket,saved,pair,frame,ptr,arg,out,word,inputs,Reg.x29,Reg.lr,RegFile.read,State.readReg64,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,e.running,ar0,live,ar1,ar2]
  · rfl

end Libp2p.YamuxStream.ARM64
