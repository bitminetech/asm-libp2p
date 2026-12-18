import Proofs.OnPartialSendARM64Lookup
namespace Libp2p.OnPartialSend.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)


theorem combine {x y : State} {left right : List (Fin 61)}
    (h : Part b s q left t x) (g : Part b s q right x y) :
    Part b s q (left++right) t y := by
  unfold Part at *
  rw [List.map_append]
  exact h.append g
def resolvePeerPath : List (Fin 61) := [12, 13, 14, 15]

theorem resolvePeer (e : CallBoundary b s q) (d : Live s t (b+48)) (mem : t.mem = staged s) (p : ptr t = ptr s) (src : arg t = arg s) (ix : t.readReg64 .x4 = peer q) (hh : t.readReg64 .x3 = q.handle) :
    ∃ u, Part b s q (resolvePeerPath) t u ∧ Live s u (b+64) ∧ u.mem = staged s ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.readReg64 .x4 = peer q ∧ u.readReg64 .x5 = slotOffset q ∧ u.readReg64 .x7 = peerAddr (ptr s) q ∧ u.readReg64 .x3 = q.handle := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := localImage e (stagedAll s)
  have state := (readFixed e 1328 (by have := e.valid.key.header; omega) (stagedAll s)).trans e.fields.start
  have sr := (stagedAll s).2.1 _ _ e.startFieldR
  have comm : word q.peers.start + peer q * 184#64 = peer q * 184#64 + word q.peers.start := BitVec.add_comm _ _

  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im state sr p src ix hh comm
  let path := resolvePeerPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+64) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = staged s ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .x4 = peer q ∧ (roll b t path).readReg64 .x5 = slotOffset q ∧ (roll b t path).readReg64 .x7 = peerAddr (ptr s) q ∧ (roll b t path).readReg64 .x3 = q.handle := by
    simp [path,resolvePeerPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,state,sr,p,src,ix,hh,comm,peerAddr,slotOffset]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (resolvePeerPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,resolvePeerPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,state,sr,p,src,ix,hh,comm,peerAddr,slotOffset]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),
      path,resolvePeerPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,state,sr,p,src,ix,hh,comm,peerAddr,slotOffset]

def readPeerPath : List (Fin 61) := [16]

theorem readPeer (e : CallBoundary b s q) (d : Live s t (b+64)) (mem : t.mem = staged s) (p : ptr t = ptr s) (src : arg t = arg s) (ix : t.readReg64 .x4 = peer q) (slot : t.readReg64 .x5 = slotOffset q) (ap : t.readReg64 .x7 = peerAddr (ptr s) q) (hh : t.readReg64 .x3 = q.handle) (range : index q < q.peers.count) :
    ∃ u, Part b s q (readPeerPath) t u ∧ Live s u (b+68) ∧ u.mem = staged s ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.readReg64 .x4 = peer q ∧ u.readReg64 .x5 = slotOffset q ∧ u.readReg64 .x7 = peerAddr (ptr s) q ∧ u.readReg64 .x3 = q.handle ∧ u.readReg64 .x8 = q.header (row q) := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := localImage e (stagedAll s)
  have hv := headerValue e range
  have gr := (stagedAll s).2.1 _ _ (e.peerRowR range)

  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im hv gr p src ix slot ap hh
  let path := readPeerPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+68) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = staged s ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .x4 = peer q ∧ (roll b t path).readReg64 .x5 = slotOffset q ∧ (roll b t path).readReg64 .x7 = peerAddr (ptr s) q ∧ (roll b t path).readReg64 .x3 = q.handle ∧ (roll b t path).readReg64 .x8 = q.header (row q) := by
    simp [path,readPeerPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,hv,gr,p,src,ix,slot,ap,hh]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (readPeerPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,readPeerPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,hv,gr,p,src,ix,slot,ap,hh]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),
      path,readPeerPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,hv,gr,p,src,ix,slot,ap,hh]

def peerGenerationPath : List (Fin 61) := [17, 18, 19]

theorem keepIndex (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
    i ≠ j := by intro eq; subst i; omega

theorem peerGeneration (e : CallBoundary b s q) (d : Live s t (b+68)) (mem : t.mem = staged s) (p : ptr t = ptr s) (src : arg t = arg s) (ix : t.readReg64 .x4 = peer q) (slot : t.readReg64 .x5 = slotOffset q) (ap : t.readReg64 .x7 = peerAddr (ptr s) q) (hh : t.readReg64 .x3 = q.handle) (val : t.readReg64 .x8 = q.header (row q)) :
    ∃ u, Part b s q (peerGenerationPath) t u ∧ Live s u (b+80) ∧ u.mem = staged s ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.readReg64 .x4 = peer q ∧ u.readReg64 .x5 = slotOffset q ∧ u.readReg64 .x7 = peerAddr (ptr s) q ∧ u.readReg64 .x3 = expected q ∧ u.readReg64 .x8 = q.header (row q) := by
  have im := localImage e (stagedAll s)
  have loc : Located b t peerGenerationPath := by
    simp [peerGenerationPath,Located,scalar,allowed,address,d.pc,mem,im,d.running,State.setPC,State.writeReg64]
  have tr : trace b t peerGenerationPath = peerGenerationPath.map (event b s q) := by
    simp [peerGenerationPath,trace,event,word,accesses,instructions,PeerRelease.ARM64.accesses,evalAddrMode,
      scalar,MemWidth.bytes,d.pc,State.setPC,State.writeReg64,address]
  refine ⟨roll b t peerGenerationPath,?_,⟨rfl,d.running,d.sp,d.fp,d.env,?_⟩,mem,p,src,ix,slot,ap,?_,val⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · intro j h a b' c
    refine Eq.trans ?_ (d.regs j h a b' c)
    simp [peerGenerationPath,roll,scalar,State.setPC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
      keepIndex j h 3#5 (by decide),keepIndex j h 6#5 (by decide)]
  · rw [expected,← hh]
    rfl

def comparePeerPath : List (Fin 61) := [20, 21]

theorem comparePeer (e : CallBoundary b s q) (d : Live s t (b+80)) (mem : t.mem = staged s) (p : ptr t = ptr s) (src : arg t = arg s) (ix : t.readReg64 .x4 = peer q) (slot : t.readReg64 .x5 = slotOffset q) (ap : t.readReg64 .x7 = peerAddr (ptr s) q) (hh : t.readReg64 .x3 = expected q) (val : t.readReg64 .x8 = q.header (row q)) :
    ∃ u, Part b s q (comparePeerPath) t u ∧ Live s u (if q.header (row q) = expected q then b+88 else b+232) ∧ u.mem = staged s ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.readReg64 .x4 = peer q ∧ u.readReg64 .x5 = slotOffset q ∧ u.readReg64 .x7 = peerAddr (ptr s) q := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := localImage e (stagedAll s)

  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im p src ix slot ap hh val
  let path := comparePeerPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (if q.header (row q) = expected q then b+88 else b+232) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = staged s ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .x4 = peer q ∧ (roll b t path).readReg64 .x5 = slotOffset q ∧ (roll b t path).readReg64 .x7 = peerAddr (ptr s) q := by
    by_cases hz : q.header (row q) = expected q <;> simp [path,comparePeerPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,p,src,ix,slot,ap,hh,val,hz,OnStreamClose.ARM64.compare_z]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (comparePeerPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    by_cases hz : q.header (row q) = expected q <;> simp [ambient,path,comparePeerPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,p,src,ix,slot,ap,hh,val,hz,OnStreamClose.ARM64.compare_z]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    by_cases hz : q.header (row q) = expected q <;> simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),
      path,comparePeerPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,p,src,ix,slot,ap,hh,val,hz,OnStreamClose.ARM64.compare_z]

theorem checkPeer (e : CallBoundary b s q) (d : Live s t (b+48)) (mem : t.mem = staged s)
    (range : index q < q.peers.count) (p : ptr t = ptr s) (src : arg t = arg s) (ix : t.readReg64 .x4 = peer q) (hh : t.readReg64 .x3 = q.handle) :
    ∃ u, Part b s q checkPath t u ∧ Live s u (if q.header (row q) = expected q then b+88 else b+232) ∧ u.mem = staged s ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.readReg64 .x4 = peer q ∧ u.readReg64 .x5 = slotOffset q ∧ u.readReg64 .x7 = peerAddr (ptr s) q := by
  obtain ⟨v,g,h,m,p,src,ix,slot,ap,hh⟩ := resolvePeer e d mem p src ix hh
  obtain ⟨w,j,h,m,p,src,ix,slot,ap,hh,val⟩ := readPeer e h m p src ix slot ap hh range
  obtain ⟨y,k,h,m,p,src,ix,slot,ap,hh,val⟩ := peerGeneration e h m p src ix slot ap hh val
  obtain ⟨z,x,rest⟩ := comparePeer e h m p src ix slot ap hh val
  exact ⟨z,combine (combine g j) (combine k x),rest⟩

end Libp2p.OnPartialSend.ARM64
