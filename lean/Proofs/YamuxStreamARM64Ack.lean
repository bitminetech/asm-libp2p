import Proofs.YamuxStreamARM64Create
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

theorem connCreating (e : CallBoundary b s q) :
    Memory.read64 (creating s q) (frame s+64) = ptr s+conn q := by
  unfold creating requested incremented
  refine Eq.trans (skipWrite (apartFrame (s:=s) (j:=64) (k:=40) (by decide) (by decide) (by decide))) ?_
  refine Eq.trans (skipWrite (apartFrame (s:=s) (j:=64) (k:=72) (by decide) (by decide) (by decide))) ?_
  exact connFound e

theorem incCreating (_e : CallBoundary b s q) :
    Memory.read64 (creating s q) (frame s+72) = q.backlog+1 := by
  unfold creating requested incremented
  refine Eq.trans (skipWrite (apartFrame (s:=s) (j:=72) (k:=40) (by decide) (by decide) (by decide))) ?_
  exact readWordWrite _ _ _

theorem ownerSub (v : Valid q) (k n : Nat) (hk : k+n ≤ 1680)
    {y : Word} (g : Contains (ptr s+conn q+word k) n y) :
    Contains (ptr s) q.stream.extent y := by
  have loc : ptr s + word ((conn q).toNat+k) = ptr s+conn q+word k := by
    simp [word,BitVec.ofNat_add,BitVec.add_assoc]
  rw [←loc] at g
  have := ownerRange v
  exact subrange _ (fixed v (by omega)) g

theorem ackStage (e : CallBoundary b s q) (st : Stable (Rest s q) (saved s) m)
    (nz : StreamNew.slot q.stream ≠ 0) :
    Stable (Rest s q) (saved s) (Memory.write64 m (ptr s+StreamNew.slot q.stream+24) 4) :=
  Stable.word st (fun _ h => .inr (.inr (.inl (StreamNew.ARM64.rowWord e.valid.stream nz s 24 (by decide) h))))

theorem countStage (e : CallBoundary b s q) (st : Stable (Rest s q) (saved s) m) :
    Stable (Rest s q) (saved s) (Memory.write64 m (ptr s+conn q+1536) (q.backlog+1)) :=
  Stable.word st (fun _ h => .inr (.inr (.inl (ownerSub e.valid 1536 8 (by decide) h))))

theorem postAck (e : CallBoundary b s q) (nz : StreamNew.slot q.stream ≠ 0)
    (j : Nat) (hj : j+8 ≤ 80) :
    Memory.read64 (Memory.write64 m (ptr s+StreamNew.slot q.stream+24) 4) (frame s+word j) =
      Memory.read64 m (frame s+word j) := by
  apply skipWrite
  intro y d g
  exact (e.stackApart y (.inl (subrange j hj d))).1
    (StreamNew.ARM64.rowWord e.valid.stream nz s 24 (by decide) g)
theorem stepNew (e : CallBoundary b s q) (d : Live s t (b+172)) (mem : t.mem = m)
    (st : Stable (Rest s q) (saved s) m)
    (v : Memory.read64 m (out s) = StreamNew.slot q.stream) :
    ∃ u, Part b s q (testNewPath) t u ∧ Live s u (if StreamNew.slot q.stream = 0 then b+216 else b+184) ∧ u.mem = m ∧ u.readReg64 .x3 = StreamNew.slot q.stream := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := loaded e (allChanges st)
  have x := keep32 e st
  have g := (grantStack e st 32 (by decide)).1
  have gr := (allChanges st).2.1 _ _ e.resultRights.1
  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im x g gr v
  let path := testNewPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (if StreamNew.slot q.stream = 0 then b+216 else b+184) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = m ∧ (roll b t path).readReg64 .x3 = StreamNew.slot q.stream := by
    by_cases hz : StreamNew.slot q.stream = 0#64 <;> simp [path,testNewPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,x,g,gr,v,hz]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (testNewPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    by_cases hz : StreamNew.slot q.stream = 0#64 <;> simp [ambient,path,testNewPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,x,g,gr,v,hz]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    by_cases hz : StreamNew.slot q.stream = 0#64 <;> simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),
      path,testNewPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,x,g,gr,v,hz]

theorem stepAck (e : CallBoundary b s q) (d : Live s t (b+184)) (mem : t.mem = m)
    (st : Stable (Rest s q) (saved s) m)
    (nz : StreamNew.slot q.stream ≠ 0)
    (val : t.readReg64 .x3 = StreamNew.slot q.stream)
    (co : Memory.read64 m (frame s+64) = ptr s+conn q)
    (inc : Memory.read64 m (frame s+72) = q.backlog+1) :
    ∃ u, Part b s q (ackPath) t u ∧ Live s u (b+244) ∧ u.mem = Memory.write64 (Memory.write64 m (ptr s+StreamNew.slot q.stream+24) 4) (ptr s+conn q+1536) (q.backlog+1) := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := loaded e (allChanges st)
  have stage := ackStage e st nz
  have im2 := loaded e (allChanges stage)
  have im3 := loaded e (allChanges (countStage e stage))
  have x := keep16 e st
  have gx := (grantStack e st 16 (by decide)).1
  have gc := (grantStack e stage 64 (by decide)).1
  have gi := (grantStack e stage 72 (by decide)).1
  have cp := (postAck (m:=m) e nz 64 (by decide)).trans co
  have count := (postAck (m:=m) e nz 72 (by decide)).trans inc
  have lo := StreamNew.ARM64.rowFit e.valid.stream nz (i:=24) (by decide)
  have w1 := (e.stateRights _ lo).2
  have loc : ptr s+word ((StreamNew.slot q.stream).toNat+24) = ptr s+StreamNew.slot q.stream+24 := by
    simp [word,BitVec.ofNat_add,BitVec.add_assoc]
  rw [loc] at w1
  have := ownerRange e.valid
  have w2 := (e.stateRights ((conn q).toNat+1536) (fixed e.valid (by omega))).2
  have loc2 : ptr s+word ((conn q).toNat+1536) = ptr s+conn q+1536 := by
    simp [word,BitVec.ofNat_add,BitVec.add_assoc]
  rw [loc2] at w2
  have g1 := ((allChanges st).2.2.1 _ _).trans w1
  have g2 := ((allChanges stage).2.2.1 _ _).trans w2
  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im im2 im3 x gx gc gi cp count val g1 g2
  let path := ackPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+244) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = Memory.write64 (Memory.write64 m (ptr s+StreamNew.slot q.stream+24) 4) (ptr s+conn q+1536) (q.backlog+1) := by
    simp [path,ackPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,im2,im3,x,gx,gc,gi,cp,count,val,g1,g2]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (ackPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,ackPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,im2,im3,x,gx,gc,gi,cp,count,val,g1,g2]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),
      path,ackPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,im2,im3,x,gx,gc,gi,cp,count,val,g1,g2]


end Libp2p.YamuxStream.ARM64
