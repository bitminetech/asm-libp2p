import Proofs.OnDialARM64Row
namespace Libp2p.OnDial.ARM64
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



theorem moveAddress (e : CallBoundary b s q) (d : Live s t (b+128)) (mem : t.mem = allocated b s q)
    (h : Stable (Rest s q) (ins s) (allocated b s q)) (nz : offset q ≠ 0)
    (r0 : t.readReg64 .x0 = ptr s) (r1 : t.readReg64 .x1 = arg s) (r2 : t.readReg64 .x2 = out s) (r3 : t.readReg64 .x3 = offset q) (r4 : t.readReg64 .x4 = word q.count) (r5 : t.readReg64 .x5 = cursor (out s) q) (r6 : t.readReg64 .x6 = word (room q)) (r7 : t.readReg64 .x7 = q.token) :
    ∃ u, Part b s q (copyPath) t u ∧ Live s u (b+168) ∧ u.mem = fields Memory.write64 (ptr s) q (allocated b s q) ∧ u.readReg64 .x0 = ptr s ∧ u.readReg64 .x1 = arg s ∧ u.readReg64 .x2 = out s ∧ u.readReg64 .x3 = offset q ∧ u.readReg64 .x4 = word q.count ∧ u.readReg64 .x5 = cursor (out s) q ∧ u.readReg64 .x6 = word (room q) ∧ u.readReg64 .x8 = row (ptr s) q ∧ u.readReg64 .x10 = arg s+64 ∧ u.readReg64 .x11 = row (ptr s) q+80 ∧ u.readReg64 .x9 = word q.idLen := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := loaded e (allChanges h)
  have w0 := ((allChanges h).2.2.1 _ _).trans ((rowRights e nz 24 (by decide)).2)
  have h0 := writeRow e nz h 24 (by decide) q.token
  have i0 := loaded e (allChanges h0)
  have a1 := (eventRead e h0 24 (by decide)).trans e.fields.addr0
  have g1 := (allChanges h0).2.1 _ _ (e.eventR 24 (by decide))
  have w1 := ((allChanges h0).2.2.1 _ _).trans ((rowRights e nz 32 (by decide)).2)
  have h1 := writeRow e nz h0 32 (by decide) q.addr0
  have a2 := (eventRead e h0 32 (by decide)).trans e.fields.addr1
  have g2 := (allChanges h0).2.1 _ _ (e.eventR 32 (by decide))
  have w2 := ((allChanges h0).2.2.1 _ _).trans ((rowRights e nz 40 (by decide)).2)
  have h2 := writeRow e nz h1 40 (by decide) q.addr1
  have i2 := loaded e (allChanges h2)
  have a3 := (eventRead e h2 40 (by decide)).trans e.fields.addr2
  have g3 := (allChanges h2).2.1 _ _ (e.eventR 40 (by decide))
  have w3 := ((allChanges h2).2.2.1 _ _).trans ((rowRights e nz 48 (by decide)).2)
  have h3 := writeRow e nz h2 48 (by decide) q.addr2
  have a4 := (eventRead e h2 48 (by decide)).trans e.fields.addr3
  have g4 := (allChanges h2).2.1 _ _ (e.eventR 48 (by decide))
  have w4 := ((allChanges h2).2.2.1 _ _).trans ((rowRights e nz 56 (by decide)).2)
  have h4 := writeRow e nz h3 56 (by decide) q.addr3
  have i4 := loaded e (allChanges h4)
  have a5 := (eventRead e h4 56 (by decide)).trans e.fields.idLen
  have g5 := (allChanges h4).2.1 _ _ (e.eventR 56 (by decide))
  have w5 := ((allChanges h4).2.2.1 _ _).trans ((rowRights e nz 72 (by decide)).2)
  have h5 := writeRow e nz h4 72 (by decide) (word q.idLen)
  have i5 := loaded e (allChanges h5)

  simp [row,BitVec.add_assoc,State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im r0 r1 r2 r3 r4 r5 r6 r7 w0 i0 a1 g1 w1 a2 g2 w2 i2 a3 g3 w3 a4 g4 w4 i4 a5 g5 w5 i5
  let path := copyPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+168) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = fields Memory.write64 (ptr s) q (allocated b s q) ∧ (roll b t path).readReg64 .x0 = ptr s ∧ (roll b t path).readReg64 .x1 = arg s ∧ (roll b t path).readReg64 .x2 = out s ∧ (roll b t path).readReg64 .x3 = offset q ∧ (roll b t path).readReg64 .x4 = word q.count ∧ (roll b t path).readReg64 .x5 = cursor (out s) q ∧ (roll b t path).readReg64 .x6 = word (room q) ∧ (roll b t path).readReg64 .x8 = row (ptr s) q ∧ (roll b t path).readReg64 .x10 = arg s+64 ∧ (roll b t path).readReg64 .x11 = row (ptr s) q+80 ∧ (roll b t path).readReg64 .x9 = word q.idLen := by
    simp [path,copyPath,Located,trace,event,eventAt,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r0,r1,r2,r3,r4,r5,r6,r7,w0,i0,a1,g1,w1,a2,g2,w2,i2,a3,g3,w3,a4,g4,w4,i4,a5,g5,w5,i5,fields,row,BitVec.add_assoc]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part AtIndex
    rw [← show trace b t (copyPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,copyPath,Located,trace,event,eventAt,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r0,r1,r2,r3,r4,r5,r6,r7,w0,i0,a1,g1,w1,a2,g2,w2,i2,a3,g3,w3,a4,g4,w4,i4,a5,g5,w5,i5,fields,row,BitVec.add_assoc]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide),keepReg i hi 14#5 (by decide),keepReg i hi 15#5 (by decide),
      path,copyPath,Located,trace,event,eventAt,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r0,r1,r2,r3,r4,r5,r6,r7,w0,i0,a1,g1,w1,a2,g2,w2,i2,a3,g3,w3,a4,g4,w4,i4,a5,g5,w5,i5,fields,row,BitVec.add_assoc]

theorem fieldsStable (e : CallBoundary b s q) (h : Stable (Rest s q) (ins s) (allocated b s q)) (nz : offset q ≠ 0) :
    Stable (Rest s q) (ins s) (fields Memory.write64 (ptr s) q (allocated b s q)) := by
  have h0 := writeRow e nz h 24 (by decide) q.token
  have h1 := writeRow e nz h0 32 (by decide) q.addr0
  have h2 := writeRow e nz h1 40 (by decide) q.addr1
  have h3 := writeRow e nz h2 48 (by decide) q.addr2
  have h4 := writeRow e nz h3 56 (by decide) q.addr3
  have h5 := writeRow e nz h4 72 (by decide) (word q.idLen)
  exact h5

end Libp2p.OnDial.ARM64
