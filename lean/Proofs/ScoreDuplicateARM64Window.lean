import Proofs.ScoreDuplicateARM64Dispatch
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

theorem inWindow (e : CallBoundary b s q) (d : Live s t (b+64)) (mem : t.mem = saved s) (r0 : ptr t = ptr s) (r1 : arg t = arg s) (r3 : t.readReg64 .x3 = seenAddr (ptr s) q) (r5 : t.readReg64 .x5 = word q.peer) (r8 : t.readReg64 .x6 = word q.topic) :
    ∃ u, Part b s q (windowPath) t u ∧ Live s u (if q.window.toNat < (18446744073709551616 - q.validated.toNat + q.now.toNat) % 18446744073709551616 then b+208 else b+104) ∧ u.mem = saved s ∧ ptr u = ptr s ∧ u.readReg64 .x5 = word q.peer ∧ u.readReg64 .x6 = word q.topic := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := localImage e (savedAll s)
  have g0 := (savedAll s).2.1 _ _ e.startFieldR
  have g1 := (savedAll s).2.1 _ _ e.windowR
  have g2 := (savedAll s).2.1 _ _ e.nowR
  have g3 := (savedAll s).2.1 _ _ e.validatedR
  have hs := (readFixed e 1344 (by have := e.valid.header; omega) (savedAll s)).trans e.fields.start
  have hcomb := readWindow e
  have hv := readValidated e
  have hn := (readArg e 32 (by decide)).trans e.fields.now
  simp only [topicAddr,word,BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 q.start) (BitVec.ofNat 64 q.topic * 456#64)] at hcomb g1

  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im r0 r1 r3 r5 r8 g0 g1 g2 g3 hs hcomb hv hn
  let path := windowPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (if q.window.toNat < (18446744073709551616 - q.validated.toNat + q.now.toNat) % 18446744073709551616 then b+208 else b+104) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = saved s ∧ ptr (roll b t path) = ptr s ∧ (roll b t path).readReg64 .x5 = word q.peer ∧ (roll b t path).readReg64 .x6 = word q.topic := by
    by_cases hz : q.window.toNat < (18446744073709551616 - q.validated.toNat + q.now.toNat) % 18446744073709551616 <;> simp [path,windowPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r0,r1,r3,r5,r8,g0,g1,g2,g3,hs,hcomb,hv,hn,hz,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,topicAddr,BitVec.add_comm (BitVec.ofNat 64 q.start) (BitVec.ofNat 64 q.topic * 456#64),BitVec.add_assoc,Nat.le_of_not_lt,BitVec.toNat_sub]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (windowPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    by_cases hz : q.window.toNat < (18446744073709551616 - q.validated.toNat + q.now.toNat) % 18446744073709551616 <;> simp [ambient,path,windowPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r0,r1,r3,r5,r8,g0,g1,g2,g3,hs,hcomb,hv,hn,hz,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,topicAddr,BitVec.add_comm (BitVec.ofNat 64 q.start) (BitVec.ofNat 64 q.topic * 456#64),BitVec.add_assoc,Nat.le_of_not_lt,BitVec.toNat_sub]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    by_cases hz : q.window.toNat < (18446744073709551616 - q.validated.toNat + q.now.toNat) % 18446744073709551616 <;> simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),
      path,windowPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r0,r1,r3,r5,r8,g0,g1,g2,g3,hs,hcomb,hv,hn,hz,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,topicAddr,BitVec.add_comm (BitVec.ofNat 64 q.start) (BitVec.ofNat 64 q.topic * 456#64),BitVec.add_assoc,Nat.le_of_not_lt,BitVec.toNat_sub]

theorem newPeer (e : CallBoundary b s q) (d : Live s t (b+160)) (mem : t.mem = saved s) (r1 : arg t = arg s) (r3 : t.readReg64 .x3 = seenAddr (ptr s) q) (r5 : t.readReg64 .x5 = word q.peer) (r6 : t.readReg64 .x6 = packed q) (pend : q.status = 0) :
    ∃ u, Part b s q (pendingPath) t u ∧ Live s u (if member q = 0#64 then b+172 else b+208) ∧ u.mem = saved s ∧ arg u = arg s ∧ u.readReg64 .x3 = seenAddr (ptr s) q ∧ u.readReg64 .x5 = word q.peer ∧ u.readReg64 .x6 = packed q := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := localImage e (savedAll s)
  have g0 := (savedAll s).2.1 _ _ e.presentR
  have hp := (readArg e 16 (by decide)).trans (e.fields.present pend)

  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im r1 r3 r5 r6 g0 hp
  let path := pendingPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (if member q = 0#64 then b+172 else b+208) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = saved s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .x3 = seenAddr (ptr s) q ∧ (roll b t path).readReg64 .x5 = word q.peer ∧ (roll b t path).readReg64 .x6 = packed q := by
    by_cases hz : member q = 0#64 <;> simp [path,pendingPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r1,r3,r5,r6,g0,hp,hz,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (pendingPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    by_cases hz : member q = 0#64 <;> simp [ambient,path,pendingPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r1,r3,r5,r6,g0,hp,hz,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    by_cases hz : member q = 0#64 <;> simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),
      path,pendingPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r1,r3,r5,r6,g0,hp,hz,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry]

theorem hasSpace (e : CallBoundary b s q) (d : Live s t (b+172)) (mem : t.mem = saved s) (r1 : arg t = arg s) (r3 : t.readReg64 .x3 = seenAddr (ptr s) q) (r5 : t.readReg64 .x5 = word q.peer) (r6 : t.readReg64 .x6 = packed q) :
    ∃ u, Part b s q (capacityPath) t u ∧ Live s u (if 12 ≤ q.entries.length then b+208 else b+184) ∧ u.mem = saved s ∧ u.readReg64 .x3 = seenAddr (ptr s) q ∧ u.readReg64 .x5 = word q.peer ∧ u.readReg64 .x6 = packed q ∧ u.readReg64 .x7 = count q := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := localImage e (savedAll s)
  have g0 := (savedAll s).2.1 _ _ e.countR
  have hcomb := (readArg e 8 (by decide)).trans e.fields.count

  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im r1 r3 r5 r6 g0 hcomb
  let path := capacityPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (if 12 ≤ q.entries.length then b+208 else b+184) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = saved s ∧ (roll b t path).readReg64 .x3 = seenAddr (ptr s) q ∧ (roll b t path).readReg64 .x5 = word q.peer ∧ (roll b t path).readReg64 .x6 = packed q ∧ (roll b t path).readReg64 .x7 = count q := by
    by_cases hz : 12 ≤ q.entries.length <;> simp [path,capacityPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r1,r3,r5,r6,g0,hcomb,hz,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,countFits e.valid,Nat.not_le,Nat.not_lt]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (capacityPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    by_cases hz : 12 ≤ q.entries.length <;> simp [ambient,path,capacityPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r1,r3,r5,r6,g0,hcomb,hz,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,countFits e.valid,Nat.not_le,Nat.not_lt]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    by_cases hz : 12 ≤ q.entries.length <;> simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),
      path,capacityPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r1,r3,r5,r6,g0,hcomb,hz,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,countFits e.valid,Nat.not_le,Nat.not_lt]


end Libp2p.ScoreDuplicate.ARM64
