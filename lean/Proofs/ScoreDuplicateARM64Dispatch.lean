import Proofs.ScoreDuplicateARM64Start
namespace Libp2p.ScoreDuplicate.ARM64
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

theorem readEntry (e : CallBoundary b s q) (d : Live s t (b+20)) (mem : t.mem = saved s) (r0 : ptr t = ptr s) (r1 : arg t = arg s) (r3 : t.readReg64 .x3 = seenAddr (ptr s) q) :
    ∃ u, Part b s q (readPath) t u ∧ Live s u (if q.status = 0#64 then b+160 else b+40) ∧ u.mem = saved s ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.readReg64 .x3 = seenAddr (ptr s) q ∧ u.readReg64 .x4 = q.status ∧ u.readReg64 .x5 = word q.peer ∧ u.readReg64 .x6 = packed q := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := localImage e (savedAll s)
  have g0 := (savedAll s).2.1 _ _ e.statusR
  have g1 := (savedAll s).2.1 _ _ e.peerR
  have g2 := (savedAll s).2.1 _ _ e.packedR
  have hs := readStatus e
  have hc := readCombined e
  have hp : Memory.read64 (saved s) (arg s) = word q.peer := by
    simpa only [word,BitVec.add_zero] using readArg e 0 (by decide)
      |>.trans (show Memory.read64 s.mem (arg s+word 0) = _ by simpa using e.fields.peer)

  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im r0 r1 r3 g0 g1 g2 hs hc hp
  let path := readPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (if q.status = 0#64 then b+160 else b+40) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = saved s ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .x3 = seenAddr (ptr s) q ∧ (roll b t path).readReg64 .x4 = q.status ∧ (roll b t path).readReg64 .x5 = word q.peer ∧ (roll b t path).readReg64 .x6 = packed q := by
    by_cases hz : q.status = 0#64 <;> simp [path,readPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r0,r1,r3,g0,g1,g2,hs,hc,hp,hz,OnStreamClose.ARM64.compare_z]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (readPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    by_cases hz : q.status = 0#64 <;> simp [ambient,path,readPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r0,r1,r3,g0,g1,g2,hs,hc,hp,hz,OnStreamClose.ARM64.compare_z]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    by_cases hz : q.status = 0#64 <;> simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),
      path,readPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r0,r1,r3,g0,g1,g2,hs,hc,hp,hz,OnStreamClose.ARM64.compare_z]

theorem checkInvalid (e : CallBoundary b s q) (d : Live s t (b+40)) (mem : t.mem = saved s) (r0 : ptr t = ptr s) (r1 : arg t = arg s) (r3 : t.readReg64 .x3 = seenAddr (ptr s) q) (r4 : t.readReg64 .x4 = q.status) (r5 : t.readReg64 .x5 = word q.peer) (r6 : t.readReg64 .x6 = packed q) :
    ∃ u, Part b s q (checkPath) t u ∧ Live s u (if q.status = 2#64 then b+132 else b+56) ∧ u.mem = saved s ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.readReg64 .x3 = seenAddr (ptr s) q ∧ u.readReg64 .x4 = q.status ∧ u.readReg64 .x5 = word q.peer ∧ u.readReg64 .x6 = word q.topic := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := localImage e (savedAll s)
  have bits := topicBits e.valid

  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im r0 r1 r3 r4 r5 r6 bits
  let path := checkPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (if q.status = 2#64 then b+132 else b+56) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = saved s ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .x3 = seenAddr (ptr s) q ∧ (roll b t path).readReg64 .x4 = q.status ∧ (roll b t path).readReg64 .x5 = word q.peer ∧ (roll b t path).readReg64 .x6 = word q.topic := by
    by_cases hz : q.status = 2#64 <;> simp [path,checkPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r0,r1,r3,r4,r5,r6,bits,hz,OnStreamClose.ARM64.compare_z]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (checkPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    by_cases hz : q.status = 2#64 <;> simp [ambient,path,checkPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r0,r1,r3,r4,r5,r6,bits,hz,OnStreamClose.ARM64.compare_z]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    by_cases hz : q.status = 2#64 <;> simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),
      path,checkPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r0,r1,r3,r4,r5,r6,bits,hz,OnStreamClose.ARM64.compare_z]

theorem checkValid (e : CallBoundary b s q) (d : Live s t (b+56)) (mem : t.mem = saved s) (r0 : ptr t = ptr s) (r1 : arg t = arg s) (r3 : t.readReg64 .x3 = seenAddr (ptr s) q) (r4 : t.readReg64 .x4 = q.status) (r5 : t.readReg64 .x5 = word q.peer) (r8 : t.readReg64 .x6 = word q.topic) :
    ∃ u, Part b s q (statusPath) t u ∧ Live s u (if q.status = 1#64 then b+64 else b+208) ∧ u.mem = saved s ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.readReg64 .x3 = seenAddr (ptr s) q ∧ u.readReg64 .x5 = word q.peer ∧ u.readReg64 .x6 = word q.topic := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := localImage e (savedAll s)

  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im r0 r1 r3 r4 r5 r8
  let path := statusPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (if q.status = 1#64 then b+64 else b+208) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = saved s ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .x3 = seenAddr (ptr s) q ∧ (roll b t path).readReg64 .x5 = word q.peer ∧ (roll b t path).readReg64 .x6 = word q.topic := by
    by_cases hz : q.status = 1#64 <;> simp [path,statusPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r0,r1,r3,r4,r5,r8,hz,OnStreamClose.ARM64.compare_z]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (statusPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    by_cases hz : q.status = 1#64 <;> simp [ambient,path,statusPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r0,r1,r3,r4,r5,r8,hz,OnStreamClose.ARM64.compare_z]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    by_cases hz : q.status = 1#64 <;> simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),
      path,statusPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r0,r1,r3,r4,r5,r8,hz,OnStreamClose.ARM64.compare_z]


end Libp2p.ScoreDuplicate.ARM64
