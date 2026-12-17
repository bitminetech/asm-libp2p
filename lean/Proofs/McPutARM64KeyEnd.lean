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

theorem keyEndRun (e : CallBoundary b s q) (d : Live s t (b+116)) (mem : t.mem = m)
    (h : Plan b s q m) (st : ptr t = ptr s) (input : arg t = arg s) (head : t.readReg64 .x3 = word q.head) (record : t.readReg64 .x4 = row (ptr s) q) :
    ∃ u, Part b s q (keyEndPath) t u ∧ Live s u (b+148) ∧ u.mem = keyEndMem s q m ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.readReg64 .x3 = word q.head ∧ u.readReg64 .x4 = row (ptr s) q := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have ch := allChanges (h.rest e)
  have im := loaded e ch
  have v4 := (argKeep e ch 104 (by decide)).trans e.fields.id3
  have r4 := ch.2.1 _ _ (e.inputR 104 (by decide))
  have w4 := (ch.2.2.1 _ _).trans (rowWrite e 32 (by unfold stride;omega))
  have h4 := h.record e 32 (by unfold stride; omega) q.id3
  have ch := allChanges (h4.rest e)
  have im4 := loaded e ch
  have v5 := (argKeep e ch 112 (by decide)).trans e.fields.topic
  have r5 := ch.2.1 _ _ (e.inputR 112 (by decide))
  have w5 := (ch.2.2.1 _ _).trans (rowWrite e 40 (by unfold stride;omega))
  have h5 := h4.record e 40 (by unfold stride; omega) q.topic
  have ch := allChanges (h5.rest e)
  have im5 := loaded e ch
  have v6 := (argKeep e ch 120 (by decide)).trans e.fields.data
  have r6 := ch.2.1 _ _ (e.inputR 120 (by decide))
  have w6 := (ch.2.2.1 _ _).trans (rowWrite e 48 (by unfold stride;omega))
  have h6 := h5.record e 48 (by unfold stride; omega) q.payload
  have ch := allChanges (h6.rest e)
  have im6 := loaded e ch
  have v7 := (argKeep e ch 128 (by decide)).trans e.fields.dataLength
  have r7 := ch.2.1 _ _ (e.inputR 128 (by decide))
  have w7 := (ch.2.2.1 _ _).trans (rowWrite e 56 (by unfold stride;omega))

  simp [State.spAligned,stack,word,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a st input head record im v4 r4 w4 im4 v5 r5 w5 im5 v6 r6 w6 im6 v7 r7 w7
  let path := keyEndPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+148) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = keyEndMem s q m ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .x3 = word q.head ∧ (roll b t path).readReg64 .x4 = row (ptr s) q := by
    simp [path,keyEndPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,st,input,head,record,im,v4,r4,w4,im4,v5,r5,w5,im5,v6,r6,w6,im6,v7,r7,w7,keyEndMem]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (keyEndPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,keyEndPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,st,input,head,record,im,v4,r4,w4,im4,v5,r5,w5,im5,v6,r6,w6,im6,v7,r7,w7,keyEndMem]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide),keepReg i hi 14#5 (by decide),keepReg i hi 15#5 (by decide),
      path,keyEndPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,st,input,head,record,im,v4,r4,w4,im4,v5,r5,w5,im5,v6,r6,w6,im6,v7,r7,w7,keyEndMem]


end Libp2p.McPut.ARM64
