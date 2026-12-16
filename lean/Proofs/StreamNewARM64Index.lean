import Proofs.StreamNewARM64Populate
namespace Libp2p.StreamNew.ARM64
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
def baseFactorPath : List (Fin 68) := [48,49,50,51]

theorem baseFactor (e : CallBoundary b s q) (d : Live s t (b+192))
    (mem : t.mem = m) (_nz : slot q ≠ 0) (ready : Ready s q m)
    (x : t.readReg64 .x0 = ptr s)
    (z : t.readReg64 .x3 = slot q)
    (c : t.readReg64 .x7 = ptr s+conn q)
    (v : t.readReg64 .x4 = q.head) :
    ∃ u, Part b s q (baseFactorPath) t u ∧ Live s u (b+208) ∧ u.mem = m ∧
      u.readReg64 .x0 = ptr s ∧
      u.readReg64 .x3 = slot q - word q.streams.offset ∧
      u.readReg64 .x7 = ptr s+conn q ∧
      u.readReg64 .x4 = q.head ∧
      u.readReg64 .x5 = word q.streams.offset ∧
      u.readReg64 .x6 = 0xd37a6f4e := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := loaded e (allChanges ready.st)
  have start := ready.start
  have g := (grantStack e ready.st 40 (by decide)).1
  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a x z c v im start g
  let path := baseFactorPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = b+208 ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = m ∧
      (roll b t path).readReg64 .x0 = ptr s ∧
      (roll b t path).readReg64 .x3 = slot q - word q.streams.offset ∧
      (roll b t path).readReg64 .x7 = ptr s+conn q ∧
      (roll b t path).readReg64 .x4 = q.head ∧
      (roll b t path).readReg64 .x5 = word q.streams.offset ∧
      (roll b t path).readReg64 .x6 = 0xd37a6f4e := by
    simp [path,baseFactorPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,x,z,c,v,im,start,g]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (baseFactorPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,baseFactorPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,x,z,c,v,im,start,g]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),
      path,baseFactorPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,x,z,c,v,im,start,g]

def highFactorPath : List (Fin 68) := [52]

theorem highFactor (e : CallBoundary b s q) (d : Live s t (b+208))
    (mem : t.mem = m) (_nz : slot q ≠ 0) (ready : Ready s q m)
    (x : t.readReg64 .x0 = ptr s)
    (z : t.readReg64 .x3 = slot q - word q.streams.offset)
    (c : t.readReg64 .x7 = ptr s+conn q)
    (v : t.readReg64 .x4 = q.head)
    (f : t.readReg64 .x5 = word q.streams.offset)
    (row : t.readReg64 .x6 = 0xd37a6f4e) :
    ∃ u, Part b s q (highFactorPath) t u ∧ Live s u (b+212) ∧ u.mem = m ∧
      u.readReg64 .x0 = ptr s ∧
      u.readReg64 .x3 = slot q - word q.streams.offset ∧
      u.readReg64 .x7 = ptr s+conn q ∧
      u.readReg64 .x4 = q.head ∧
      u.readReg64 .x5 = word q.streams.offset ∧
      u.readReg64 .x6 = 0x1d37a6f4e := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := loaded e (allChanges ready.st)
  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a x z c v f row im
  let path := highFactorPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = b+212 ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = m ∧
      (roll b t path).readReg64 .x0 = ptr s ∧
      (roll b t path).readReg64 .x3 = slot q - word q.streams.offset ∧
      (roll b t path).readReg64 .x7 = ptr s+conn q ∧
      (roll b t path).readReg64 .x4 = q.head ∧
      (roll b t path).readReg64 .x5 = word q.streams.offset ∧
      (roll b t path).readReg64 .x6 = 0x1d37a6f4e := by
    simp [path,highFactorPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,x,z,c,v,f,row,im]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (highFactorPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,highFactorPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,x,z,c,v,f,row,im]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),
      path,highFactorPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,x,z,c,v,f,row,im]

def slotIndexPath : List (Fin 68) := [53,54]

theorem slotIndex (e : CallBoundary b s q) (d : Live s t (b+212))
    (mem : t.mem = m) (nz : slot q ≠ 0) (ready : Ready s q m)
    (x : t.readReg64 .x0 = ptr s)
    (z : t.readReg64 .x3 = slot q - word q.streams.offset)
    (c : t.readReg64 .x7 = ptr s+conn q)
    (v : t.readReg64 .x4 = q.head)
    (f : t.readReg64 .x5 = word q.streams.offset)
    (row : t.readReg64 .x6 = 0x1d37a6f4e) :
    ∃ u, Part b s q (slotIndexPath) t u ∧ Live s u (b+220) ∧ u.mem = m ∧
      u.readReg64 .x0 = ptr s ∧
      u.readReg64 .x3 = index q ∧
      u.readReg64 .x7 = ptr s+conn q ∧
      u.readReg64 .x4 = q.head ∧
      u.readReg64 .x5 = word q.streams.offset := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := loaded e (allChanges ready.st)
  have idx := streamIndex e.valid nz
  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a x z c v f row im idx
  let path := slotIndexPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = b+220 ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = m ∧
      (roll b t path).readReg64 .x0 = ptr s ∧
      (roll b t path).readReg64 .x3 = index q ∧
      (roll b t path).readReg64 .x7 = ptr s+conn q ∧
      (roll b t path).readReg64 .x4 = q.head ∧
      (roll b t path).readReg64 .x5 = word q.streams.offset := by
    simp [path,slotIndexPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,x,z,c,v,f,row,im,idx,extract_value]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (slotIndexPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,slotIndexPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,x,z,c,v,f,row,im,idx,extract_value]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),
      path,slotIndexPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,x,z,c,v,f,row,im,idx,extract_value]


end Libp2p.StreamNew.ARM64
