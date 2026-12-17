import Proofs.OnAcceptedARM64Row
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



def movePath : List (Fin 59) := [28, 29, 30, 31, 32]
def phasePath : List (Fin 59) := [33, 34, 35, 36, 37, 38]

theorem moveAddress (e : CallBoundary b s q) (d : Live s t (b+112)) (mem : t.mem = allocated b s q)
    (h : Stable (Rest s q) (ins s) (allocated b s q))
    (nz : offset q ≠ 0)
    (r0 : t.readReg64 .x0 = ptr s) (r1 : t.readReg64 .x1 = arg s) (r2 : t.readReg64 .x2 = out s) (r3 : t.readReg64 .x3 = offset q) (r4 : t.readReg64 .x4 = word q.count) (r5 : t.readReg64 .x5 = cursor (out s) q) (r6 : t.readReg64 .x6 = word (room q)) (r7 : t.readReg64 .x7 = q.token) :
    ∃ u, Part b s q (movePath) t u ∧ Live s u (b+132) ∧ u.mem = addressed s q (allocated b s q) ∧ u.readReg64 .x0 = ptr s ∧ u.readReg64 .x2 = out s ∧ u.readReg64 .x3 = offset q ∧ u.readReg64 .x4 = word q.count ∧ u.readReg64 .x5 = cursor (out s) q ∧ u.readReg64 .x6 = word (room q) ∧ u.readReg64 .x7 = q.token ∧ u.readReg64 .x8 = row (ptr s) q := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := loaded e (allChanges h)
  have a0 := (eventRead e h 24 (by decide)).trans e.fields.addr0
  have g0 := (allChanges h).2.1 _ _ (e.eventR 24 (by decide))
  have w0 := ((allChanges h).2.2.1 _ _).trans (rowRights e nz 32 (by decide)).2
  have h0 := writeRow e nz h 32 (by decide) q.addr0
  have a1 := (eventRead e h 32 (by decide)).trans e.fields.addr1
  have g1 := (allChanges h).2.1 _ _ (e.eventR 32 (by decide))
  have w1 := ((allChanges h).2.2.1 _ _).trans (rowRights e nz 40 (by decide)).2
  have h1 := writeRow e nz h0 40 (by decide) q.addr1
  have i1 := loaded e (allChanges h1)
  have a2 := (eventRead e h1 40 (by decide)).trans e.fields.addr2
  have g2 := (allChanges h1).2.1 _ _ (e.eventR 40 (by decide))
  have w2 := ((allChanges h1).2.2.1 _ _).trans (rowRights e nz 48 (by decide)).2
  have h2 := writeRow e nz h1 48 (by decide) q.addr2
  have a3 := (eventRead e h1 48 (by decide)).trans e.fields.addr3
  have g3 := (allChanges h1).2.1 _ _ (e.eventR 48 (by decide))
  have w3 := ((allChanges h1).2.2.1 _ _).trans (rowRights e nz 56 (by decide)).2
  have h3 := writeRow e nz h2 56 (by decide) q.addr3
  have i3 := loaded e (allChanges h3)

  simp [addressed,configured,setup,row,BitVec.add_assoc,State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im r0 r1 r2 r3 r4 r5 r6 r7 a0 g0 w0 a1 g1 w1 i1 a2 g2 w2 a3 g3 w3 i3
  let path := movePath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+132) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = addressed s q (allocated b s q) ∧ (roll b t path).readReg64 .x0 = ptr s ∧ (roll b t path).readReg64 .x2 = out s ∧ (roll b t path).readReg64 .x3 = offset q ∧ (roll b t path).readReg64 .x4 = word q.count ∧ (roll b t path).readReg64 .x5 = cursor (out s) q ∧ (roll b t path).readReg64 .x6 = word (room q) ∧ (roll b t path).readReg64 .x7 = q.token ∧ (roll b t path).readReg64 .x8 = row (ptr s) q := by
    simp [path,movePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r0,r1,r2,r3,r4,r5,r6,r7,a0,g0,w0,a1,g1,w1,i1,a2,g2,w2,a3,g3,w3,i3,row,addressed,BitVec.add_assoc]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (movePath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,movePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r0,r1,r2,r3,r4,r5,r6,r7,a0,g0,w0,a1,g1,w1,i1,a2,g2,w2,a3,g3,w3,i3,row,addressed,BitVec.add_assoc]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),
      path,movePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r0,r1,r2,r3,r4,r5,r6,r7,a0,g0,w0,a1,g1,w1,i1,a2,g2,w2,a3,g3,w3,i3,row,addressed,BitVec.add_assoc]

def writePath : List (Fin 59) := [33,34,35,36]
def branchPath : List (Fin 59) := [37,38]
def makePath : List (Fin 59) := [33,34,35]
def storePath : List (Fin 59) := [36]
def part33 : List (Fin 59) := [33]
theorem load33 {old : Word} (e : CallBoundary b s q) (d : Live s t (b+132)) (mem : t.mem = m)
    (val : m.read64 (row (ptr s) q) = old)
    (i3 : HasImage b m)
    (gr : m.canRead (row (ptr s) q) 8 = true)
    (r0 : t.readReg64 .x0 = ptr s) (r2 : t.readReg64 .x2 = out s) (r3 : t.readReg64 .x3 = offset q) (r4 : t.readReg64 .x4 = word q.count) (r5 : t.readReg64 .x5 = cursor (out s) q) (r6 : t.readReg64 .x6 = word (room q)) (r7 : t.readReg64 .x7 = q.token) (rowPtr : t.readReg64 .x8 = row (ptr s) q) :
    ∃ u, Part b s q (part33) t u ∧ Live s u (b+136) ∧ u.mem = m ∧ u.readReg64 .x0 = ptr s ∧ u.readReg64 .x2 = out s ∧ u.readReg64 .x3 = offset q ∧ u.readReg64 .x4 = word q.count ∧ u.readReg64 .x5 = cursor (out s) q ∧ u.readReg64 .x6 = word (room q) ∧ u.readReg64 .x7 = q.token ∧ u.readReg64 .x9 = old ∧ u.readReg64 .x8 = row (ptr s) q := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have rn : room q % 18446744073709551616 = room q := roomNat e.valid
  simp [-BitVec.reduceHShiftLeft,row,BitVec.add_assoc,State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a val r0 r2 r3 r4 r5 r6 r7 rowPtr i3 gr
  let path := part33
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+136) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = m ∧ (roll b t path).readReg64 .x0 = ptr s ∧ (roll b t path).readReg64 .x2 = out s ∧ (roll b t path).readReg64 .x3 = offset q ∧ (roll b t path).readReg64 .x4 = word q.count ∧ (roll b t path).readReg64 .x5 = cursor (out s) q ∧ (roll b t path).readReg64 .x6 = word (room q) ∧ (roll b t path).readReg64 .x7 = q.token ∧ (roll b t path).readReg64 .x9 = old ∧ (roll b t path).readReg64 .x8 = row (ptr s) q := by
    simp [-BitVec.reduceHShiftLeft,path,part33,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,val,r0,r2,r3,r4,r5,r6,r7,rowPtr,i3,gr,row,rn,Nat.not_le,Nat.not_lt,show (32#64).toNat = 32 by decide,VarintLength.ARM64.compare_carry,BitVec.add_assoc]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (part33) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [-BitVec.reduceHShiftLeft,ambient,path,part33,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,val,r0,r2,r3,r4,r5,r6,r7,rowPtr,i3,gr,row,rn,Nat.not_le,Nat.not_lt,show (32#64).toNat = 32 by decide,VarintLength.ARM64.compare_carry,BitVec.add_assoc]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [-BitVec.reduceHShiftLeft,ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),
      path,part33,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,val,r0,r2,r3,r4,r5,r6,r7,rowPtr,i3,gr,row,rn,Nat.not_le,Nat.not_lt,show (32#64).toNat = 32 by decide,VarintLength.ARM64.compare_carry,BitVec.add_assoc]

def part34 : List (Fin 59) := [34]
theorem load34 {old : Word} (e : CallBoundary b s q) (d : Live s t (b+136)) (mem : t.mem = m)
    (val : t.readReg64 .x9 = old)
    (i3 : HasImage b m)
    (r0 : t.readReg64 .x0 = ptr s) (r2 : t.readReg64 .x2 = out s) (r3 : t.readReg64 .x3 = offset q) (r4 : t.readReg64 .x4 = word q.count) (r5 : t.readReg64 .x5 = cursor (out s) q) (r6 : t.readReg64 .x6 = word (room q)) (r7 : t.readReg64 .x7 = q.token) (rowPtr : t.readReg64 .x8 = row (ptr s) q) :
    ∃ u, Part b s q (part34) t u ∧ Live s u (b+140) ∧ u.mem = m ∧ u.readReg64 .x0 = ptr s ∧ u.readReg64 .x2 = out s ∧ u.readReg64 .x3 = offset q ∧ u.readReg64 .x4 = word q.count ∧ u.readReg64 .x5 = cursor (out s) q ∧ u.readReg64 .x6 = word (room q) ∧ u.readReg64 .x7 = q.token ∧ u.readReg64 .x9 = old ∧ u.readReg64 .x8 = row (ptr s) q ∧ u.readReg64 .x10 = 2#64 := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have rn : room q % 18446744073709551616 = room q := roomNat e.valid
  simp [-BitVec.reduceHShiftLeft,row,BitVec.add_assoc,State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a val r0 r2 r3 r4 r5 r6 r7 rowPtr i3
  let path := part34
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+140) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = m ∧ (roll b t path).readReg64 .x0 = ptr s ∧ (roll b t path).readReg64 .x2 = out s ∧ (roll b t path).readReg64 .x3 = offset q ∧ (roll b t path).readReg64 .x4 = word q.count ∧ (roll b t path).readReg64 .x5 = cursor (out s) q ∧ (roll b t path).readReg64 .x6 = word (room q) ∧ (roll b t path).readReg64 .x7 = q.token ∧ (roll b t path).readReg64 .x9 = old ∧ (roll b t path).readReg64 .x8 = row (ptr s) q ∧ (roll b t path).readReg64 .x10 = 2#64 := by
    simp [-BitVec.reduceHShiftLeft,path,part34,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,val,r0,r2,r3,r4,r5,r6,r7,rowPtr,i3,row,rn,Nat.not_le,Nat.not_lt,show (32#64).toNat = 32 by decide,VarintLength.ARM64.compare_carry,BitVec.add_assoc]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (part34) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [-BitVec.reduceHShiftLeft,ambient,path,part34,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,val,r0,r2,r3,r4,r5,r6,r7,rowPtr,i3,row,rn,Nat.not_le,Nat.not_lt,show (32#64).toNat = 32 by decide,VarintLength.ARM64.compare_carry,BitVec.add_assoc]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [-BitVec.reduceHShiftLeft,ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),
      path,part34,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,val,r0,r2,r3,r4,r5,r6,r7,rowPtr,i3,row,rn,Nat.not_le,Nat.not_lt,show (32#64).toNat = 32 by decide,VarintLength.ARM64.compare_carry,BitVec.add_assoc]

def part35 : List (Fin 59) := [35]
theorem load35 {old : Word} (e : CallBoundary b s q) (d : Live s t (b+140)) (mem : t.mem = m)
    (two : t.readReg64 .x10 = 2#64)
    (val : t.readReg64 .x9 = old)
    (i3 : HasImage b m)
    (r0 : t.readReg64 .x0 = ptr s) (r2 : t.readReg64 .x2 = out s) (r3 : t.readReg64 .x3 = offset q) (r4 : t.readReg64 .x4 = word q.count) (r5 : t.readReg64 .x5 = cursor (out s) q) (r6 : t.readReg64 .x6 = word (room q)) (r7 : t.readReg64 .x7 = q.token) (rowPtr : t.readReg64 .x8 = row (ptr s) q) :
    ∃ u, Part b s q (part35) t u ∧ Live s u (b+144) ∧ u.mem = m ∧ u.readReg64 .x0 = ptr s ∧ u.readReg64 .x2 = out s ∧ u.readReg64 .x3 = offset q ∧ u.readReg64 .x4 = word q.count ∧ u.readReg64 .x5 = cursor (out s) q ∧ u.readReg64 .x6 = word (room q) ∧ u.readReg64 .x7 = q.token ∧ u.readReg64 .x9 = old ∧ u.readReg64 .x8 = row (ptr s) q ∧ u.readReg64 .x10 = old + (2#64 <<< 32) := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have rn : room q % 18446744073709551616 = room q := roomNat e.valid
  simp [-BitVec.reduceHShiftLeft,row,BitVec.add_assoc,State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a val two r0 r2 r3 r4 r5 r6 r7 rowPtr i3
  let path := part35
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+144) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = m ∧ (roll b t path).readReg64 .x0 = ptr s ∧ (roll b t path).readReg64 .x2 = out s ∧ (roll b t path).readReg64 .x3 = offset q ∧ (roll b t path).readReg64 .x4 = word q.count ∧ (roll b t path).readReg64 .x5 = cursor (out s) q ∧ (roll b t path).readReg64 .x6 = word (room q) ∧ (roll b t path).readReg64 .x7 = q.token ∧ (roll b t path).readReg64 .x9 = old ∧ (roll b t path).readReg64 .x8 = row (ptr s) q ∧ (roll b t path).readReg64 .x10 = old + (2#64 <<< 32) := by
    simp [-BitVec.reduceHShiftLeft,path,part35,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,val,two,r0,r2,r3,r4,r5,r6,r7,rowPtr,i3,row,rn,Nat.not_le,Nat.not_lt,show (32#64).toNat = 32 by decide,VarintLength.ARM64.compare_carry,BitVec.add_assoc]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (part35) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [-BitVec.reduceHShiftLeft,ambient,path,part35,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,val,two,r0,r2,r3,r4,r5,r6,r7,rowPtr,i3,row,rn,Nat.not_le,Nat.not_lt,show (32#64).toNat = 32 by decide,VarintLength.ARM64.compare_carry,BitVec.add_assoc]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [-BitVec.reduceHShiftLeft,ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),
      path,part35,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,val,two,r0,r2,r3,r4,r5,r6,r7,rowPtr,i3,row,rn,Nat.not_le,Nat.not_lt,show (32#64).toNat = 32 by decide,VarintLength.ARM64.compare_carry,BitVec.add_assoc]

theorem makePhase {old : Word} (e : CallBoundary b s q) (d : Live s t (b+132)) (mem : t.mem = m)
    (val : m.read64 (row (ptr s) q) = old)
    (i3 : HasImage b m)
    (gr : m.canRead (row (ptr s) q) 8 = true)
    (r0 : t.readReg64 .x0 = ptr s) (r2 : t.readReg64 .x2 = out s) (r3 : t.readReg64 .x3 = offset q) (r4 : t.readReg64 .x4 = word q.count) (r5 : t.readReg64 .x5 = cursor (out s) q) (r6 : t.readReg64 .x6 = word (room q)) (r7 : t.readReg64 .x7 = q.token) (rowPtr : t.readReg64 .x8 = row (ptr s) q) :
    ∃ u, Part b s q (makePath) t u ∧ Live s u (b+144) ∧ u.mem = m ∧ u.readReg64 .x0 = ptr s ∧ u.readReg64 .x2 = out s ∧ u.readReg64 .x3 = offset q ∧ u.readReg64 .x4 = word q.count ∧ u.readReg64 .x5 = cursor (out s) q ∧ u.readReg64 .x6 = word (room q) ∧ u.readReg64 .x7 = q.token ∧ u.readReg64 .x9 = old ∧ u.readReg64 .x8 = row (ptr s) q ∧ u.readReg64 .x10 = old + (2#64 <<< 32) := by
  obtain ⟨x,j,d1,m1,a0,a2,a3,a4,a5,a6,a7,a9,a8⟩ := load33 e d mem val i3 gr r0 r2 r3 r4 r5 r6 r7 rowPtr
  obtain ⟨y,k,d2,m2,b0,b2,b3,b4,b5,b6,b7,b9,b8,b10⟩ := load34 e d1 m1 a9 i3 a0 a2 a3 a4 a5 a6 a7 a8
  obtain ⟨u,l,post⟩ := load35 e d2 m2 b10 b9 i3 b0 b2 b3 b4 b5 b6 b7 b8
  refine ⟨u,?_,post⟩
  unfold Part
  rw [show makePath = part33 ++ part34 ++ part35 from rfl,List.map_append,List.map_append]
  exact Segment.append (Segment.append j k) l

theorem storePhase {old newVal : Word} (gen : t.readReg64 .x9 = old) (value : t.readReg64 .x10 = newVal) (e : CallBoundary b s q) (d : Live s t (b+144)) (mem : t.mem = m)
    (i3 : HasImage b m)
    (gw : m.canWrite (row (ptr s) q) 8 = true)
    (r0 : t.readReg64 .x0 = ptr s) (r2 : t.readReg64 .x2 = out s) (r3 : t.readReg64 .x3 = offset q) (r4 : t.readReg64 .x4 = word q.count) (r5 : t.readReg64 .x5 = cursor (out s) q) (r6 : t.readReg64 .x6 = word (room q)) (r7 : t.readReg64 .x7 = q.token) (rowPtr : t.readReg64 .x8 = row (ptr s) q) :
    ∃ u, Part b s q (storePath) t u ∧ Live s u (b+148) ∧ u.mem = m.write64 (row (ptr s) q) (newVal) ∧ u.readReg64 .x0 = ptr s ∧ u.readReg64 .x2 = out s ∧ u.readReg64 .x3 = offset q ∧ u.readReg64 .x4 = word q.count ∧ u.readReg64 .x5 = cursor (out s) q ∧ u.readReg64 .x6 = word (room q) ∧ u.readReg64 .x7 = q.token ∧ u.readReg64 .x9 = old := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have rn : room q % 18446744073709551616 = room q := roomNat e.valid
  simp [row,BitVec.add_assoc,State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a gen value r0 r2 r3 r4 r5 r6 r7 rowPtr i3 gw
  let path := storePath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+148) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = m.write64 (row (ptr s) q) (newVal) ∧ (roll b t path).readReg64 .x0 = ptr s ∧ (roll b t path).readReg64 .x2 = out s ∧ (roll b t path).readReg64 .x3 = offset q ∧ (roll b t path).readReg64 .x4 = word q.count ∧ (roll b t path).readReg64 .x5 = cursor (out s) q ∧ (roll b t path).readReg64 .x6 = word (room q) ∧ (roll b t path).readReg64 .x7 = q.token ∧ (roll b t path).readReg64 .x9 = old := by
    simp [path,storePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,gen,value,r0,r2,r3,r4,r5,r6,r7,rowPtr,i3,gw,row,gen,value,rn,Nat.not_le,Nat.not_lt,show (32#64).toNat = 32 by decide,VarintLength.ARM64.compare_carry,BitVec.add_assoc]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (storePath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,storePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,gen,value,r0,r2,r3,r4,r5,r6,r7,rowPtr,i3,gw,row,gen,value,rn,Nat.not_le,Nat.not_lt,show (32#64).toNat = 32 by decide,VarintLength.ARM64.compare_carry,BitVec.add_assoc]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),
      path,storePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,gen,value,r0,r2,r3,r4,r5,r6,r7,rowPtr,i3,gw,row,gen,value,rn,Nat.not_le,Nat.not_lt,show (32#64).toNat = 32 by decide,VarintLength.ARM64.compare_carry,BitVec.add_assoc]

theorem moveShift {x y : Word} (m : x + 8589934592#64 = y) : x + (2#64 <<< 32) = y := by
  rw [show (2#64 <<< 32) = 8589934592#64 by decide +kernel,m]

theorem writePhase {old newVal : Word} (move : old + 8589934592#64 = newVal) (e : CallBoundary b s q) (d : Live s t (b+132)) (mem : t.mem = m)
    (val : m.read64 (row (ptr s) q) = old)
    (i3 : HasImage b m)
    (gr : m.canRead (row (ptr s) q) 8 = true)
    (gw : m.canWrite (row (ptr s) q) 8 = true)
    (r0 : t.readReg64 .x0 = ptr s) (r2 : t.readReg64 .x2 = out s) (r3 : t.readReg64 .x3 = offset q) (r4 : t.readReg64 .x4 = word q.count) (r5 : t.readReg64 .x5 = cursor (out s) q) (r6 : t.readReg64 .x6 = word (room q)) (r7 : t.readReg64 .x7 = q.token) (rowPtr : t.readReg64 .x8 = row (ptr s) q) :
    ∃ u, Part b s q (writePath) t u ∧ Live s u (b+148) ∧ u.mem = m.write64 (row (ptr s) q) (newVal) ∧ u.readReg64 .x0 = ptr s ∧ u.readReg64 .x2 = out s ∧ u.readReg64 .x3 = offset q ∧ u.readReg64 .x4 = word q.count ∧ u.readReg64 .x5 = cursor (out s) q ∧ u.readReg64 .x6 = word (room q) ∧ u.readReg64 .x7 = q.token ∧ u.readReg64 .x9 = old := by
  obtain ⟨x,part,d',m',g0,g2,g3,g4,g5,g6,g7,g9,g8,g10⟩ := makePhase e d mem val i3 gr r0 r2 r3 r4 r5 r6 r7 rowPtr
  obtain ⟨u,br,rest⟩ := storePhase g9 (g10.trans (moveShift move)) e d' m' i3 gw g0 g2 g3 g4 g5 g6 g7 g8
  refine ⟨u,?_,rest⟩
  unfold Part
  rw [show writePath = makePath ++ storePath from rfl,List.map_append]
  exact Segment.append part br

theorem branchPhase (e : CallBoundary b s q) (d : Live s t (b+148)) (mem : t.mem = m)
    (last : HasImage b m)
    (r0 : t.readReg64 .x0 = ptr s) (r2 : t.readReg64 .x2 = out s) (r3 : t.readReg64 .x3 = offset q) (r4 : t.readReg64 .x4 = word q.count) (r5 : t.readReg64 .x5 = cursor (out s) q) (r6 : t.readReg64 .x6 = word (room q)) (r7 : t.readReg64 .x7 = q.token) (hdr : t.readReg64 .x9 = header q) :
    ∃ u, Part b s q (branchPath) t u ∧ Live s u (if room q < 32 then b+216 else b+156) ∧ u.mem = m ∧ u.readReg64 .x0 = ptr s ∧ u.readReg64 .x2 = out s ∧ u.readReg64 .x3 = offset q ∧ u.readReg64 .x4 = word q.count ∧ u.readReg64 .x5 = cursor (out s) q ∧ u.readReg64 .x7 = q.token ∧ u.readReg64 .x9 = header q := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have rn : room q % 18446744073709551616 = room q := roomNat e.valid
  have move : header q + 8589934592#64 = security q := enterSecurity q
  simp [row,BitVec.add_assoc,State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a r0 r2 r3 r4 r5 r6 r7 hdr last
  let path := branchPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (if room q < 32 then b+216 else b+156) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = m ∧ (roll b t path).readReg64 .x0 = ptr s ∧ (roll b t path).readReg64 .x2 = out s ∧ (roll b t path).readReg64 .x3 = offset q ∧ (roll b t path).readReg64 .x4 = word q.count ∧ (roll b t path).readReg64 .x5 = cursor (out s) q ∧ (roll b t path).readReg64 .x7 = q.token ∧ (roll b t path).readReg64 .x9 = header q := by
    by_cases hz : room q < 32 <;> simp [path,branchPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,r0,r2,r3,r4,r5,r6,r7,hdr,last,row,move,rn,hz,Nat.not_le,Nat.not_lt,show (32#64).toNat = 32 by decide,VarintLength.ARM64.compare_carry,BitVec.add_assoc]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (branchPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    by_cases hz : room q < 32 <;> simp [ambient,path,branchPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,r0,r2,r3,r4,r5,r6,r7,hdr,last,row,move,rn,hz,Nat.not_le,Nat.not_lt,show (32#64).toNat = 32 by decide,VarintLength.ARM64.compare_carry,BitVec.add_assoc]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    by_cases hz : room q < 32 <;> simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),
      path,branchPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,r0,r2,r3,r4,r5,r6,r7,hdr,last,row,move,rn,hz,Nat.not_le,Nat.not_lt,show (32#64).toNat = 32 by decide,VarintLength.ARM64.compare_carry,BitVec.add_assoc]

theorem stagePhase (e : CallBoundary b s q) (d : Live s t (b+132)) (mem : t.mem = m)
    (val : m.read64 (row (ptr s) q) = header q)
    (i3 : HasImage b m)
    (gr : m.canRead (row (ptr s) q) 8 = true)
    (gw : m.canWrite (row (ptr s) q) 8 = true)
    (last : HasImage b (m.write64 (row (ptr s) q) (security q)))
    (r0 : t.readReg64 .x0 = ptr s) (r2 : t.readReg64 .x2 = out s) (r3 : t.readReg64 .x3 = offset q) (r4 : t.readReg64 .x4 = word q.count) (r5 : t.readReg64 .x5 = cursor (out s) q) (r6 : t.readReg64 .x6 = word (room q)) (r7 : t.readReg64 .x7 = q.token) (rowPtr : t.readReg64 .x8 = row (ptr s) q) :
    ∃ u, Part b s q (phasePath) t u ∧ Live s u (if room q < 32 then b+216 else b+156) ∧ u.mem = m.write64 (row (ptr s) q) (security q) ∧ u.readReg64 .x0 = ptr s ∧ u.readReg64 .x2 = out s ∧ u.readReg64 .x3 = offset q ∧ u.readReg64 .x4 = word q.count ∧ u.readReg64 .x5 = cursor (out s) q ∧ u.readReg64 .x7 = q.token ∧ u.readReg64 .x9 = header q := by
  obtain ⟨x,part,d',m',g0,g2,g3,g4,g5,g6,g7,g9⟩ := writePhase (enterSecurity q) e d mem val i3 gr gw r0 r2 r3 r4 r5 r6 r7 rowPtr
  obtain ⟨u,br,rest⟩ := branchPhase e d' m' last g0 g2 g3 g4 g5 g6 g7 g9
  refine ⟨u,?_,rest⟩
  unfold Part
  rw [show phasePath = writePath ++ branchPath from rfl,List.map_append]
  exact Segment.append part br

theorem setPhase (e : CallBoundary b s q) (d : Live s t (b+132)) (mem : t.mem = addressed s q (allocated b s q))
    (h : Stable (Rest s q) (ins s) (allocated b s q))
    (nz : offset q ≠ 0)
    (v : View Memory.read64 (ptr s) (frame s+56) q.allocation (allocated b s q) (word (OnAccepted.start q)))
(r0 : t.readReg64 .x0 = ptr s) (r2 : t.readReg64 .x2 = out s) (r3 : t.readReg64 .x3 = offset q) (r4 : t.readReg64 .x4 = word q.count) (r5 : t.readReg64 .x5 = cursor (out s) q) (r6 : t.readReg64 .x6 = word (room q)) (r7 : t.readReg64 .x7 = q.token) (rowPtr : t.readReg64 .x8 = row (ptr s) q) :
    ∃ u, Part b s q (phasePath) t u ∧ Live s u (if room q < 32 then b+216 else b+156) ∧ u.mem = configured b s q ∧ u.readReg64 .x0 = ptr s ∧ u.readReg64 .x2 = out s ∧ u.readReg64 .x3 = offset q ∧ u.readReg64 .x4 = word q.count ∧ u.readReg64 .x5 = cursor (out s) q ∧ u.readReg64 .x7 = q.token ∧ u.readReg64 .x9 = header q := by
  have val : Memory.read64 (addressed s q (allocated b s q)) (row (ptr s) q) = header q :=
    (priorHeader s q (allocated b s q)).trans (v.2 nz).1
  have h0 := writeRow e nz h 32 (by decide) q.addr0
  have h1 := writeRow e nz h0 40 (by decide) q.addr1
  have h2 := writeRow e nz h1 48 (by decide) q.addr2
  have h3 := writeRow e nz h2 56 (by decide) q.addr3
  have i3 : HasImage b (addressed s q (allocated b s q)) := loaded e (allChanges h3)
  have storeEq : configured b s q = (addressed s q (allocated b s q)).write64 (row (ptr s) q) (security q) := rfl
  have gr : (addressed s q (allocated b s q)).canRead (row (ptr s) q+word 0) 8 = true := (allChanges h3).2.1 _ _ (rowRights e nz 0 (by decide)).1
  have gw : (addressed s q (allocated b s q)).canWrite (row (ptr s) q+word 0) 8 = true := ((allChanges h3).2.2.1 _ _).trans (rowRights e nz 0 (by decide)).2
  have last := loaded e (allChanges (configuredRest e nz h))

  rw [storeEq] at last ⊢
  exact stagePhase e d mem val i3 (by simpa [word] using gr) (by simpa [word] using gw) last r0 r2 r3 r4 r5 r6 r7 rowPtr

theorem prepare (e : CallBoundary b s q) (d : Live s t (b+112)) (mem : t.mem = allocated b s q)
    (h : Stable (Rest s q) (ins s) (allocated b s q))
    (nz : offset q ≠ 0)
    (v : View Memory.read64 (ptr s) (frame s+56) q.allocation (allocated b s q) (word (OnAccepted.start q)))
    (r0 : t.readReg64 .x0 = ptr s) (r1 : t.readReg64 .x1 = arg s) (r2 : t.readReg64 .x2 = out s) (r3 : t.readReg64 .x3 = offset q) (r4 : t.readReg64 .x4 = word q.count) (r5 : t.readReg64 .x5 = cursor (out s) q) (r6 : t.readReg64 .x6 = word (room q)) (r7 : t.readReg64 .x7 = q.token) :
    ∃ u, Part b s q copyPath t u ∧ Live s u (if room q < 32 then b+216 else b+156) ∧ u.mem = configured b s q ∧ u.readReg64 .x0 = ptr s ∧ u.readReg64 .x2 = out s ∧ u.readReg64 .x3 = offset q ∧ u.readReg64 .x4 = word q.count ∧ u.readReg64 .x5 = cursor (out s) q ∧ u.readReg64 .x7 = q.token ∧ u.readReg64 .x9 = header q := by
  obtain ⟨x,move,d',m,g0,g2,g3,g4,g5,g6,g7,addr⟩ :=
    moveAddress e d mem h nz r0 r1 r2 r3 r4 r5 r6 r7
  obtain ⟨u,phase,rest⟩ := setPhase e d' m h nz v g0 g2 g3 g4 g5 g6 g7 addr
  refine ⟨u,?_,rest⟩
  unfold Part
  rw [show copyPath = movePath ++ phasePath from rfl,List.map_append]
  exact Segment.append move phase

end Libp2p.OnAccepted.ARM64
