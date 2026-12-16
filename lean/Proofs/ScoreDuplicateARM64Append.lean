import Proofs.ScoreDuplicateARM64Insert
namespace Libp2p.ScoreDuplicate.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

def slotPath : List (Fin 55) := [46,47,48]
def bumpPath : List (Fin 55) := [49,50]
def saveHeaderPath : List (Fin 55) := [51]

theorem slotStep (e : CallBoundary b s q) (d : Live s t (b+184)) (mem : t.mem = saved s) (r3 : t.readReg64 .x3 = seenAddr (ptr s) q) (r5 : t.readReg64 .x5 = word q.peer) (r6 : t.readReg64 .x6 = packed q) (r7 : t.readReg64 .x7 = count q) (free : q.entries.length < 12) :
    ∃ u, Part b s q (slotPath) t u ∧ Live s u (b+196) ∧ u.mem = withPeer s q ∧ u.readReg64 .x3 = seenAddr (ptr s) q ∧ u.readReg64 .x6 = packed q := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := localImage e (savedAll s)
  have gp := e.slotW free
  have g := (savedAll s).2.2.1
  unfold slot at gp
  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a r3 r5 r6 r7 im gp g
  let path := slotPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+196) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = withPeer s q ∧ (roll b t path).readReg64 .x3 = seenAddr (ptr s) q ∧ (roll b t path).readReg64 .x6 = packed q := by
    simp [path,slotPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,r3,r5,r6,r7,im,gp,g,withPeer,half,slot,BitVec.setWidth_ofNat_of_le (by decide : 16 ≤ 64)]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (slotPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,slotPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,r3,r5,r6,r7,im,gp,g,withPeer,half,slot,BitVec.setWidth_ofNat_of_le (by decide : 16 ≤ 64)]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),
      path,slotPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,r3,r5,r6,r7,im,gp,g,withPeer,half,slot,BitVec.setWidth_ofNat_of_le (by decide : 16 ≤ 64)]

theorem bump {w : Word} (_e : CallBoundary b s q) (d : Live s t (b+196)) (mem : t.mem = m) (r3 : t.readReg64 .x3 = seenAddr (ptr s) q) (r6 : t.readReg64 .x6 = w) (im1 : HasImage b m) (_gh : m.canWrite (seenAddr (ptr s) q+64) 8 = true) :
    ∃ u, Part b s q (bumpPath) t u ∧ Live s u (b+204) ∧ u.mem = m ∧ u.readReg64 .x3 = seenAddr (ptr s) q ∧ u.readReg64 .x6 = w + 4294967296#64 := by
  have im : HasImage b t.mem := mem.symm ▸ im1
  have loc : Located b t bumpPath := ⟨d.pc,d.running,im,trivial,rfl,d.running,im,trivial,trivial⟩
  have traceEq : trace b t bumpPath = bumpPath.map (event b s q) := by
    change [(t.pc,[]),(b+200,[])] = [(b+196,[]),(b+200,[])]
    rw [d.pc]
  refine ⟨roll b t bumpPath,?_,⟨rfl,d.running,d.sp,?_,d.env,?_⟩,mem,?_,?_⟩
  · unfold Part
    rw [← traceEq]
    exact loc.run
  · exact d.fp
  · intro i hi a b' c
    have h6 : i ≠ 6#5 := by intro eq; subst i; contradiction
    have h8 : i ≠ 8#5 := by intro eq; subst i; contradiction
    refine Eq.trans ?_ (d.regs i hi a b' c)
    simp [roll,bumpPath,scalar,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,h6,h8,a,b',c]
  · exact r3
  · rw [← r6]
    rfl

theorem saveHeader {w : Word} (e : CallBoundary b s q) (d : Live s t (b+204)) (mem : t.mem = m) (r3 : t.readReg64 .x3 = seenAddr (ptr s) q) (r6 : t.readReg64 .x6 = w) (im1 : HasImage b m) (gh : m.canWrite (seenAddr (ptr s) q+64) 8 = true) :
    ∃ u, Part b s q (saveHeaderPath) t u ∧ Live s u (b+208) ∧ u.mem = Memory.write64 (m) (seenAddr (ptr s) q+64) w := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a r3 r6 im1 gh
  let path := saveHeaderPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+208) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = Memory.write64 (m) (seenAddr (ptr s) q+64) w := by
    simp [path,saveHeaderPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,r3,r6,im1,gh]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (saveHeaderPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,saveHeaderPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,r3,r6,im1,gh]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),
      path,saveHeaderPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,r3,r6,im1,gh]

theorem appendSlot (e : CallBoundary b s q) (d : Live s t (b+184)) (mem : t.mem = saved s) (r3 : t.readReg64 .x3 = seenAddr (ptr s) q) (r5 : t.readReg64 .x5 = word q.peer) (r6 : t.readReg64 .x6 = packed q) (r7 : t.readReg64 .x7 = count q) (free : q.entries.length < 12) :
    ∃ u, Part b s q (appendPath) t u ∧ Live s u (b+208) ∧ u.mem = appendPeer Memory.write64 half (ptr s) q (saved s) := by
  obtain ⟨u,part,l,m,x,y⟩ := slotStep e d mem r3 r5 r6 r7 free
  have stable := allChanges (putPeer s e.valid free)
  have gh : (withPeer s q).canWrite (seenAddr (ptr s) q+64) 8 = true :=
    (stable.2.2.1 _ _).trans e.headerW
  obtain ⟨w,mid,ll,mm,xx,yy⟩ := bump e l m x y (loaded e stable) gh
  obtain ⟨v,last,d',vm⟩ := saveHeader e ll mm xx yy (loaded e stable) gh
  change v.mem = Memory.write64 (withPeer s q) (seenAddr (ptr s) q+64) (packed q + 0x100000000) at vm
  rw [increment] at vm
  exact ⟨v,Segment.append part (Segment.append mid last),d',vm⟩

end Libp2p.ScoreDuplicate.ARM64
