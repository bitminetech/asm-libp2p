import Proofs.SeenAddARM64Record
namespace Libp2p.SeenAdd.ARM64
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

theorem clearRun (e : CallBoundary b s q) (d : Live s t (b+188)) (mem : t.mem = m)
    (h : Plan b s q m) (st : ptr t = ptr s) (input : arg t = arg s) (head : t.readReg64 .x3 = word q.head) (record : t.readReg64 .x4 = row (ptr s) q) :
    ∃ u, Part b s q (clearPath) t u ∧ Live s u (b+204) ∧ u.mem = clearMem s q m ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.readReg64 .x3 = word q.head ∧ u.readReg64 .x4 = row (ptr s) q := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have ch := allChanges (h.rest e)
  have im := loaded e ch
  have w8 := (ch.2.2.1 _ _).trans (rowWrite e 56 (by decide))
  have h8 := h.record e 56 (by decide) 0
  have ch := allChanges (h8.rest e)
  have im8 := loaded e ch
  have w9 := (ch.2.2.1 _ _).trans (rowWrite e 72 (by decide))
  have h9 := h8.record e 72 (by decide) 0
  have ch := allChanges (h9.rest e)
  have im9 := loaded e ch
  have w10 := (ch.2.2.1 _ _).trans (rowWrite e 80 (by decide))
  have h10 := h9.record e 80 (by decide) 0
  have ch := allChanges (h10.rest e)
  have im10 := loaded e ch
  have w11 := (ch.2.2.1 _ _).trans (rowWrite e 88 (by decide))

  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a st input head record im w8 im8 w9 im9 w10 im10 w11
  let path := clearPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+204) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = clearMem s q m ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .x3 = word q.head ∧ (roll b t path).readReg64 .x4 = row (ptr s) q := by
    simp [path,clearPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,st,input,head,record,im,w8,im8,w9,im9,w10,im10,w11,clearMem]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (clearPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,clearPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,st,input,head,record,im,w8,im8,w9,im9,w10,im10,w11,clearMem]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide),keepReg i hi 14#5 (by decide),keepReg i hi 15#5 (by decide),
      path,clearPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,st,input,head,record,im,w8,im8,w9,im9,w10,im10,w11,clearMem]


end Libp2p.SeenAdd.ARM64
