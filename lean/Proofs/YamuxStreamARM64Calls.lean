import Proofs.YamuxStreamARM64Reads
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
theorem readArg (e : CallBoundary b s q) (h : Stable (Rest s q) (saved s) m)
    (i : Nat) (hi : i+8 ≤ 24) :
    m.read64 (arg s+word i) = s.mem.read64 (arg s+word i) := by
  apply (allChanges h).read64
  intro j hj a
  exact (e.separate _ a).2.1 (subrange i hi ⟨⟨j,hj⟩,rfl⟩)

theorem switchedRest (s : State) (q : Request) :
    Stable (Rest s q) (saved s) (switched s q) :=
  (foundRest s q).word (fun _ a => .inr (.inl (innerWord s 16 (by decide) a)))
theorem incrementedRest (s : State) (q : Request) :
    Stable (Rest s q) (saved s) (incremented s q) :=
  (foundRest s q).word (fun _ a => .inr (.inl (innerWord s 32 (by decide) a)))
theorem requestedRest (s : State) (q : Request) :
    Stable (Rest s q) (saved s) (requested s q) :=
  (incrementedRest s q).word (fun _ a => .inr (.inl (innerWord s 0 (by decide) a)))

theorem creatingRest (s : State) (q : Request) :
    Stable (Rest s q) (saved s) (creating s q) :=
  requestedRest s q

theorem againRest (s : State) (q : Request) :
    Stable (Rest s q) (saved s) (again s q) :=
  switchedRest s q

theorem otherArgs (e : CallBoundary b s q) (d : Live s t (b+80)) (mem : t.mem = found s q) (o : out t = out s) :
    ∃ u, Part b s q (otherPath) t u ∧ Live s u (b-1008) ∧ u.mem = again s q ∧ ptr u = (ptr s) ∧ arg u = (frame s+40) ∧ out u = out s ∧ u.readReg64 .lr = b+96 := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have st := foundRest s q
  have im := loaded e (allChanges st)
  have g56 := (grantStack e st 56 (by decide)).2
  have st1 := switchedRest s q
  have im1 := loaded e (allChanges st1)
  have g16 := (grantStack e st1 16 (by decide)).1
  have x := keep16 e st1
  simp [switched,State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im o g56 im1 g16 x
  let path := otherPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b-1008) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = again s q ∧ ptr (roll b t path) = (ptr s) ∧ arg (roll b t path) = (frame s+40) ∧ out (roll b t path) = out s ∧ (roll b t path).readReg64 .lr = b+96 := by
    simp [path,otherPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,o,g56,im1,g16,x,switched,again]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (otherPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,otherPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,o,g56,im1,g16,x,switched,again]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),
      path,otherPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,o,g56,im1,g16,x,switched,again]

theorem otherCall (e : CallBoundary b s q) (d : Live s t (b+80)) (mem : t.mem = found s q) (o : out t = out s) :
    ∃ u, Part b s q otherPath t u ∧ Held s u ∧
      AtCall s u (b-1008) (b+96) (ptr s) (frame s+40) (again s q) ∧ out u = out s := by
  obtain ⟨u,part,h,memory,state,input,outEq,retEq⟩ := otherArgs e d mem o
  exact ⟨u,part,⟨h.fp,h.env,h.regs⟩,⟨h.pc,h.running,h.sp,retEq,state,input,memory⟩,outEq⟩

theorem makeArgs (e : CallBoundary b s q) (d : Live s t (b+140)) (mem : t.mem = found s q) (o : out t = out s)
    (val : t.readReg64 .x4 = q.backlog) :
    ∃ u, Part b s q (makePath) t u ∧ Live s u (b-8048) ∧ u.mem = creating s q ∧ ptr u = (ptr s) ∧ arg u = (frame s+40) ∧ out u = out s ∧ u.readReg64 .lr = b+172 := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have st := foundRest s q
  have im := loaded e (allChanges st)
  have g72 := (grantStack e st 72 (by decide)).2
  have st1 := incrementedRest s q
  have im1 := loaded e (allChanges st1)
  have g16 := (grantStack e st1 16 (by decide)).1
  have x := keep16 e st1
  have g24 := (grantStack e st1 24 (by decide)).1
  have g40 := (grantStack e st1 40 (by decide)).2
  have im2 := loaded e (allChanges (requestedRest s q))
  have y := keep24 e st1
  have addr := readArg e st1 0 (by decide)
  simp only [show word 0 = 0#64 from rfl,BitVec.add_zero] at addr
  have owner := addr.trans e.fields.connection
  have gr := (allChanges st1).2.1 _ _ e.flagsR
  simp [requested,incremented,State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im o val g72 im1 g16 x g24 g40 im2 y owner gr
  let path := makePath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b-8048) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = creating s q ∧ ptr (roll b t path) = (ptr s) ∧ arg (roll b t path) = (frame s+40) ∧ out (roll b t path) = out s ∧ (roll b t path).readReg64 .lr = b+172 := by
    simp [path,makePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,o,val,g72,im1,g16,x,g24,g40,im2,y,owner,gr,requested,incremented,creating]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (makePath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,makePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,o,val,g72,im1,g16,x,g24,g40,im2,y,owner,gr,requested,incremented,creating]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),
      path,makePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,o,val,g72,im1,g16,x,g24,g40,im2,y,owner,gr,requested,incremented,creating]

theorem makeCall (e : CallBoundary b s q) (d : Live s t (b+140)) (mem : t.mem = found s q) (o : out t = out s)
    (val : t.readReg64 .x4 = q.backlog) :
    ∃ u, Part b s q makePath t u ∧ Held s u ∧
      AtCall s u (b-8048) (b+172) (ptr s) (frame s+40) (creating s q) ∧ out u = out s := by
  obtain ⟨u,part,h,memory,state,input,outEq,retEq⟩ := makeArgs e d mem o val
  exact ⟨u,part,⟨h.fp,h.env,h.regs⟩,⟨h.pc,h.running,h.sp,retEq,state,input,memory⟩,outEq⟩

theorem resetArgs (e : CallBoundary b s q) (d : Live s t (b+216)) (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m)
    (co : Memory.read64 m (frame s+64) = ptr s+conn q) :
    ∃ u, Part b s q (resetPath) t u ∧ Live s u (b-912) ∧ u.mem = resetting m ∧ ptr u = (ptr s+conn q+1632) ∧ arg u = (frame s+48) ∧ u.readReg64 .lr = b+232 := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := loaded e (allChanges st)
  have g64 := (grantStack e st 64 (by decide)).1
  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im co g64
  let path := resetPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b-912) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = resetting m ∧ ptr (roll b t path) = (ptr s+conn q+1632) ∧ arg (roll b t path) = (frame s+48) ∧ (roll b t path).readReg64 .lr = b+232 := by
    simp [path,resetPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,co,g64,resetting]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (resetPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,resetPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,co,g64,resetting]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),
      path,resetPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,co,g64,resetting]

theorem resetCall (e : CallBoundary b s q) (d : Live s t (b+216)) (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m)
    (co : Memory.read64 m (frame s+64) = ptr s+conn q) :
    ∃ u, Part b s q resetPath t u ∧ Held s u ∧
      AtCall s u (b-912) (b+232) (ptr s+conn q+1632) (frame s+48) (resetting m) := by
  obtain ⟨u,part,h,memory,state,input,retEq⟩ := resetArgs e d mem st co
  exact ⟨u,part,⟨h.fp,h.env,h.regs⟩,⟨h.pc,h.running,h.sp,retEq,state,input,memory⟩⟩

end Libp2p.YamuxStream.ARM64
