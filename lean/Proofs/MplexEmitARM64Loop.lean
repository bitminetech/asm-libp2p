import Proofs.MplexEmitARM64Bytes
namespace Libp2p.MplexEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open StreamReset.ARM64 (widen thenWrite)
open VarintLength.ARM64 (ambient)

variable {b : Word} {s t u : State} {q : Request} {initial : Cursor}
  {m n : Memory} {rs : List Record} {z : Spot} {P : Word → Prop}

def Carry (s : State) (q : Request) (c : Cursor) (t : State) :=
  t.sp = frame s ∧ t.status = .Running ∧ kept s t ∧
  t.readReg64 .x19 = dst s+q.skip ∧ t.readReg64 .x20 = (buffers s).stream q ∧
  t.readReg64 .x22 = dst s+q.skip+q.capacity ∧ t.readReg64 .x23 = c.flags ∧
  t.readReg64 .x24 = q.id ∧ t.readReg64 .x27 = ptr s ∧
  t.readReg64 .x28 = receipt s ∧ t.readReg64 .x29 = frame s

@[local simp] private theorem sc89 (base : Word) (s : State) : scalar base s 89 = (
    let next := address base (4*(89+1))
    ((s.writeReg64 .x3 (r64 s .x3+1)).writeReg64 .x2 ((s.mem.read8 (r64 s .x3)).setWidth 64)).setPC next) := rfl
@[local simp] private theorem sc90 (base : Word) (s : State) : scalar base s 90 = (
    let next := address base (4*(90+1))
    ((s.setMem (s.mem.write8 (r64 s .x0) ((r64 s .x2).setWidth 8))).writeReg64 .x0 ((r64 s .x0)+1)).setPC next) := rfl
@[local simp] private theorem sc91 (base : Word) (s : State) : scalar base s 91 = (
    let next := address base (4*(91+1))
    ((s.setPState (VarintLength.ARM64.compareFlags (r64 s .x1) (0x1))).writeReg64 .x1 (r64 s .x1 - 0x1)).setPC next) := rfl
@[local simp] private theorem sc92 (base : Word) (s : State) : scalar base s 92 = (
    let next := address base (4*(92+1))
    if !s.pstate.z then s.setPC (base+356) else s.setPC next) := rfl

def atKey (s : State) (q : Request) (c : Cursor) (h : Header)
    (loc src out : Word) (count : Nat) (t : State) : Prop :=
  t.pc = loc ∧ Carry s q c t ∧
  t.readReg64 .x21 = (buffers s).pos q c ∧ t.readReg64 .x25 = h.kind ∧
  t.readReg64 .x26 = h.length ∧ t.readReg64 .x3 = src ∧ t.readReg64 .x0 = out ∧
  t.readReg64 .x1 = word count

theorem oneKey (e : Boundary b s q initial) (c : Cursor) (h : Header)
    (src out : Word) (l : Nat) (hl : l < 20) (x : BitVec 8)
    (st : Stable (rest s q) (spills s) t.mem)
    (atLoop : atKey s q c h (b+356) src out (l+1) t)
    (hx : localBytes s src) (hd : targetBytes s q out)
    (value : Memory.read8 t.mem src = x) :
    ∃ u, Segment b t (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c src out [89, 90, 91, 92]) u ∧
      u.mem = Memory.write8 t.mem out x ∧
      atKey s q c h (if l = 0 then b+372 else b+356) (src+1) (out+1) l u := by
  obtain ⟨pc,⟨sp,live,⟨k1,k2,k3,k4,k5⟩,conn,stream,limit,flags,wire,state,addr,fp⟩,pos,kind,len,source,dest,left⟩ := atLoop
  have im := loaded e (allChanges st)
  have im' := loaded e (allChanges (ChunkTake.ARM64.byteStable st (outRest s q _ hd) x))
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  have loadOk := (allChanges st).2.1 src 1 (stackByteAt e hx)
  have storeOk := ((allChanges st).2.2.1 out 1).trans (outputByteAt e hd)
  simp [word,BitVec.add_assoc,BitVec.sub_eq_add_neg,BitVec.ofNat_add,ptr,dst,receipt,arg,buffers,
      Addresses.stream,Addresses.pos,State.readReg64,RegFile.read,Reg.x29,ambient] at sp live k1 k2 k3 k4 k5 conn stream limit flags wire state addr fp pc pos kind len source dest left loadOk storeOk value im aligned running
  let y := roll b t [89, 90, 91, 92]
  have check : ∀ y : State, y = roll b t [89, 90, 91, 92] →
      Located b t [89, 90, 91, 92] ∧ trace b t [89, 90, 91, 92] = block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c src out [89, 90, 91, 92] ∧
      y.mem = Memory.write8 t.mem out x ∧
      atKey s q c h (if l = 0 then b+372 else b+356) (src+1) (out+1) l y := by
    intro y hy
    by_cases hz : l = 0
    · subst l

      simp [hy,event,block,trace,Located,roll,atKey,Carry,kept,word,BitVec.add_assoc,BitVec.sub_eq_add_neg,BitVec.ofNat_add,ptr,dst,receipt,arg,buffers,
      Addresses.stream,Addresses.pos,State.readReg64,RegFile.read,Reg.x29,ambient,
        State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,AllocSlot.ARM64.compare_z,im,im',aligned,running,extendVal,sp,live,k1,k2,k3,k4,k5,conn,stream,limit,flags,wire,state,addr,fp,pc,pos,kind,len,source,dest,left,loadOk,storeOk,value]
    · have nz : BitVec.ofNat 64 l ≠ 0#64 := by bv_omega
      have ne : BitVec.ofNat 64 l + 1#64 ≠ 1#64 := by bv_omega
      simp [hy,event,block,trace,Located,roll,atKey,Carry,kept,word,BitVec.add_assoc,BitVec.sub_eq_add_neg,BitVec.ofNat_add,ptr,dst,receipt,arg,buffers,
      Addresses.stream,Addresses.pos,State.readReg64,RegFile.read,Reg.x29,ambient,
        State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,AllocSlot.ARM64.compare_z,im,im',aligned,running,extendVal,hz,nz,ne,sp,live,k1,k2,k3,k4,k5,conn,stream,limit,flags,wire,state,addr,fp,pc,pos,kind,len,source,dest,left,loadOk,storeOk,value]
  obtain ⟨loc,tr,mem,ctrl⟩ := check y rfl
  refine ⟨y,?_,mem,ctrl⟩
  rw [← tr]
  exact loc.run

@[local simp] private theorem sc95 (base : Word) (s : State) : scalar base s 95 = (
    let next := address base (4*(95+1))
    ((s.writeReg64 .x3 (r64 s .x3+1)).writeReg64 .x2 ((s.mem.read8 (r64 s .x3)).setWidth 64)).setPC next) := rfl
@[local simp] private theorem sc96 (base : Word) (s : State) : scalar base s 96 = (
    let next := address base (4*(96+1))
    ((s.setMem (s.mem.write8 (r64 s .x0) ((r64 s .x2).setWidth 8))).writeReg64 .x0 ((r64 s .x0)+1)).setPC next) := rfl
@[local simp] private theorem sc97 (base : Word) (s : State) : scalar base s 97 = (
    let next := address base (4*(97+1))
    ((s.setPState (VarintLength.ARM64.compareFlags (r64 s .x1) (0x1))).writeReg64 .x1 (r64 s .x1 - 0x1)).setPC next) := rfl
@[local simp] private theorem sc98 (base : Word) (s : State) : scalar base s 98 = (
    let next := address base (4*(98+1))
    if !s.pstate.z then s.setPC (base+380) else s.setPC next) := rfl

def atLen (s : State) (q : Request) (c : Cursor) (h : Header)
    (loc src out : Word) (count : Nat) (t : State) : Prop :=
  t.pc = loc ∧ Carry s q c t ∧
  t.readReg64 .x21 = (buffers s).pos q c ∧ t.readReg64 .x25 = h.kind ∧
  t.readReg64 .x26 = h.length ∧ t.readReg64 .x3 = src ∧ t.readReg64 .x0 = out ∧
  t.readReg64 .x1 = word count

theorem oneLen (e : Boundary b s q initial) (c : Cursor) (h : Header)
    (src out : Word) (l : Nat) (hl : l < 20) (x : BitVec 8)
    (st : Stable (rest s q) (spills s) t.mem)
    (atLoop : atLen s q c h (b+380) src out (l+1) t)
    (hx : localBytes s src) (hd : targetBytes s q out)
    (value : Memory.read8 t.mem src = x) :
    ∃ u, Segment b t (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c src out [95, 96, 97, 98]) u ∧
      u.mem = Memory.write8 t.mem out x ∧
      atLen s q c h (if l = 0 then b+396 else b+380) (src+1) (out+1) l u := by
  obtain ⟨pc,⟨sp,live,⟨k1,k2,k3,k4,k5⟩,conn,stream,limit,flags,wire,state,addr,fp⟩,pos,kind,len,source,dest,left⟩ := atLoop
  have im := loaded e (allChanges st)
  have im' := loaded e (allChanges (ChunkTake.ARM64.byteStable st (outRest s q _ hd) x))
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  have loadOk := (allChanges st).2.1 src 1 (stackByteAt e hx)
  have storeOk := ((allChanges st).2.2.1 out 1).trans (outputByteAt e hd)
  simp [word,BitVec.add_assoc,BitVec.sub_eq_add_neg,BitVec.ofNat_add,ptr,dst,receipt,arg,buffers,
      Addresses.stream,Addresses.pos,State.readReg64,RegFile.read,Reg.x29,ambient] at sp live k1 k2 k3 k4 k5 conn stream limit flags wire state addr fp pc pos kind len source dest left loadOk storeOk value im aligned running
  let y := roll b t [95, 96, 97, 98]
  have check : ∀ y : State, y = roll b t [95, 96, 97, 98] →
      Located b t [95, 96, 97, 98] ∧ trace b t [95, 96, 97, 98] = block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c src out [95, 96, 97, 98] ∧
      y.mem = Memory.write8 t.mem out x ∧
      atLen s q c h (if l = 0 then b+396 else b+380) (src+1) (out+1) l y := by
    intro y hy
    by_cases hz : l = 0
    · subst l

      simp [hy,event,block,trace,Located,roll,atLen,Carry,kept,word,BitVec.add_assoc,BitVec.sub_eq_add_neg,BitVec.ofNat_add,ptr,dst,receipt,arg,buffers,
      Addresses.stream,Addresses.pos,State.readReg64,RegFile.read,Reg.x29,ambient,
        State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,AllocSlot.ARM64.compare_z,im,im',aligned,running,extendVal,sp,live,k1,k2,k3,k4,k5,conn,stream,limit,flags,wire,state,addr,fp,pc,pos,kind,len,source,dest,left,loadOk,storeOk,value]
    · have nz : BitVec.ofNat 64 l ≠ 0#64 := by bv_omega
      have ne : BitVec.ofNat 64 l + 1#64 ≠ 1#64 := by bv_omega
      simp [hy,event,block,trace,Located,roll,atLen,Carry,kept,word,BitVec.add_assoc,BitVec.sub_eq_add_neg,BitVec.ofNat_add,ptr,dst,receipt,arg,buffers,
      Addresses.stream,Addresses.pos,State.readReg64,RegFile.read,Reg.x29,ambient,
        State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,AllocSlot.ARM64.compare_z,im,im',aligned,running,extendVal,hz,nz,ne,sp,live,k1,k2,k3,k4,k5,conn,stream,limit,flags,wire,state,addr,fp,pc,pos,kind,len,source,dest,left,loadOk,storeOk,value]
  obtain ⟨loc,tr,mem,ctrl⟩ := check y rfl
  refine ⟨y,?_,mem,ctrl⟩
  rw [← tr]
  exact loc.run

@[local simp] private theorem sc108 (base : Word) (s : State) : scalar base s 108 = (
    let next := address base (4*(108+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x26 (r64 s .x26 - 0x1)) := rfl
@[local simp] private theorem sc109 (base : Word) (s : State) : scalar base s 109 = (
    let next := address base (4*(109+1))
    (s.writeReg64 .x9 ((s.mem.read8 (r64 s .x14 + r64 s .x26)).setWidth 64)).setPC next) := rfl
@[local simp] private theorem sc110 (base : Word) (s : State) : scalar base s 110 = (
    let next := address base (4*(110+1))
    ((s.setMem (s.mem.write8 (r64 s .x21) ((r64 s .x9).setWidth 8))).writeReg64 .x21 ((r64 s .x21)+1)).setPC next) := rfl
@[local simp] private theorem sc111 (base : Word) (s : State) : scalar base s 111 = (
    let next := address base (4*(111+1))
    if r64 s .x26 ≠ 0 then s.setPC (base+432) else s.setPC next) := rfl

def atName (s : State) (q : Request) (c : Cursor) (_h : Header)
    (loc _src out : Word) (count : Nat) (t : State) : Prop :=
  t.pc = loc ∧ Carry s q c t ∧
  t.readReg64 .x14 = frame s+96 ∧ t.readReg64 .x21 = out ∧ t.readReg64 .x26 = word count

theorem oneName (e : Boundary b s q initial) (c : Cursor) (h : Header)
    (src out : Word) (l : Nat) (hl : l < 20) (x : BitVec 8)
    (st : Stable (rest s q) (spills s) t.mem)
    (atLoop : atName s q c h (b+432) src out (l+1) t)
    (hs : frame s+96 + word l = src) (hx : localBytes s src) (hd : targetBytes s q out)
    (value : Memory.read8 t.mem src = x) :
    ∃ u, Segment b t (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c src out [108, 109, 110, 111]) u ∧
      u.mem = Memory.write8 t.mem out x ∧
      atName s q c h (if l = 0 then b+448 else b+432) (src-1) (out+1) l u := by
  obtain ⟨pc,⟨sp,live,⟨k1,k2,k3,k4,k5⟩,conn,stream,limit,flags,wire,state,addr,fp⟩,baseDigit,dest,left⟩ := atLoop
  have im := loaded e (allChanges st)
  have im' := loaded e (allChanges (ChunkTake.ARM64.byteStable st (outRest s q _ hd) x))
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  have loadOk := (allChanges st).2.1 src 1 (stackByteAt e hx)
  have storeOk := ((allChanges st).2.2.1 out 1).trans (outputByteAt e hd)
  have sourceEq : frame s+96 + word l = src := hs
  simp [word,BitVec.add_assoc,BitVec.sub_eq_add_neg,BitVec.ofNat_add,ptr,dst,receipt,arg,buffers,
      Addresses.stream,Addresses.pos,State.readReg64,RegFile.read,Reg.x29,ambient] at sp live k1 k2 k3 k4 k5 conn stream limit flags wire state addr fp pc baseDigit dest left loadOk storeOk value im aligned running sourceEq
  let y := roll b t [108, 109, 110, 111]
  have check : ∀ y : State, y = roll b t [108, 109, 110, 111] →
      Located b t [108, 109, 110, 111] ∧ trace b t [108, 109, 110, 111] = block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c src out [108, 109, 110, 111] ∧
      y.mem = Memory.write8 t.mem out x ∧
      atName s q c h (if l = 0 then b+448 else b+432) (src-1) (out+1) l y := by
    intro y hy
    by_cases hz : l = 0
    · subst l
      simp at sourceEq
      simp [hy,event,block,trace,Located,roll,atName,Carry,kept,word,BitVec.add_assoc,BitVec.sub_eq_add_neg,BitVec.ofNat_add,ptr,dst,receipt,arg,buffers,
      Addresses.stream,Addresses.pos,State.readReg64,RegFile.read,Reg.x29,ambient,
        State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,AllocSlot.ARM64.compare_z,im,im',aligned,running,extendVal,sourceEq,sp,live,k1,k2,k3,k4,k5,conn,stream,limit,flags,wire,state,addr,fp,pc,baseDigit,dest,left,loadOk,storeOk,value]
    · have nz : BitVec.ofNat 64 l ≠ 0#64 := by bv_omega
      have ne : BitVec.ofNat 64 l + 1#64 ≠ 1#64 := by bv_omega
      simp [hy,event,block,trace,Located,roll,atName,Carry,kept,word,BitVec.add_assoc,BitVec.sub_eq_add_neg,BitVec.ofNat_add,ptr,dst,receipt,arg,buffers,
      Addresses.stream,Addresses.pos,State.readReg64,RegFile.read,Reg.x29,ambient,
        State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,AllocSlot.ARM64.compare_z,im,im',aligned,running,extendVal,sourceEq,hz,nz,ne,sp,live,k1,k2,k3,k4,k5,conn,stream,limit,flags,wire,state,addr,fp,pc,baseDigit,dest,left,loadOk,storeOk,value]
  obtain ⟨loc,tr,mem,ctrl⟩ := check y rfl
  refine ⟨y,?_,mem,ctrl⟩
  rw [← tr]
  exact loc.run


end Libp2p.MplexEmit.ARM64
