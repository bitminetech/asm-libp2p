import Proofs.McPutARM64Record
namespace Libp2p.McPut.ARM64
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

theorem keyStartRun (e : CallBoundary b s q) (d : Live s t (b+84)) (mem : t.mem = m)
    (h : Plan b s q m) (st : ptr t = ptr s) (input : arg t = arg s) (head : t.readReg64 .x3 = word q.head) (record : t.readReg64 .x4 = row (ptr s) q) :
    ∃ u, Part b s q (keyStartPath) t u ∧ Live s u (b+116) ∧ u.mem = keyStartMem s q m ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.readReg64 .x3 = word q.head ∧ u.readReg64 .x4 = row (ptr s) q := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have ch := allChanges (h.rest e)
  have im := loaded e ch
  have v0 := (argKeep e ch 72 (by decide)).trans e.fields.length
  have r0 := ch.2.1 _ _ (e.inputR 72 (by decide))
  have w0 := (ch.2.2.1 _ _).trans (rowWrite e 0 (by unfold stride;omega))
  have h0 := h.record e 0 (by unfold stride; omega) (word q.length)
  have ch := allChanges (h0.rest e)
  have im0 := loaded e ch
  have v1 := (argKeep e ch 80 (by decide)).trans e.fields.id0
  have r1 := ch.2.1 _ _ (e.inputR 80 (by decide))
  have w1 := (ch.2.2.1 _ _).trans (rowWrite e 8 (by unfold stride;omega))
  have h1 := h0.record e 8 (by unfold stride; omega) q.id0
  have ch := allChanges (h1.rest e)
  have im1 := loaded e ch
  have v2 := (argKeep e ch 88 (by decide)).trans e.fields.id1
  have r2 := ch.2.1 _ _ (e.inputR 88 (by decide))
  have w2 := (ch.2.2.1 _ _).trans (rowWrite e 16 (by unfold stride;omega))
  have h2 := h1.record e 16 (by unfold stride; omega) q.id1
  have ch := allChanges (h2.rest e)
  have im2 := loaded e ch
  have v3 := (argKeep e ch 96 (by decide)).trans e.fields.id2
  have r3 := ch.2.1 _ _ (e.inputR 96 (by decide))
  have w3 := (ch.2.2.1 _ _).trans (rowWrite e 24 (by unfold stride;omega))

  simp [State.spAligned,stack,word,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a st input head record im v0 r0 w0 im0 v1 r1 w1 im1 v2 r2 w2 im2 v3 r3 w3
  let path := keyStartPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+116) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = keyStartMem s q m ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .x3 = word q.head ∧ (roll b t path).readReg64 .x4 = row (ptr s) q := by
    simp [path,keyStartPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,st,input,head,record,im,v0,r0,w0,im0,v1,r1,w1,im1,v2,r2,w2,im2,v3,r3,w3,keyStartMem]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (keyStartPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,keyStartPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,st,input,head,record,im,v0,r0,w0,im0,v1,r1,w1,im1,v2,r2,w2,im2,v3,r3,w3,keyStartMem]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide),keepReg i hi 14#5 (by decide),keepReg i hi 15#5 (by decide),
      path,keyStartPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,st,input,head,record,im,v0,r0,w0,im0,v1,r1,w1,im1,v2,r2,w2,im2,v3,r3,w3,keyStartMem]


end Libp2p.McPut.ARM64
