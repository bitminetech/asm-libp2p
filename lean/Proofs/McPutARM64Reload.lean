import Proofs.McPutARM64Header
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

theorem reload (e : CallBoundary b s q) (d : Live s t (b+64)) (mem : t.mem = indexed b s q) :
    ∃ u, Part b s q (reloadPath) t u ∧ Live s u (b+84) ∧ u.mem = indexed b s q ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.readReg64 .x3 = word q.head ∧ u.readReg64 .x4 = row (ptr s) q := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have h := (afterAdd e).rest e
  have ch := allChanges h
  have im := loaded e ch
  have data := (argKeep e ch 24 (by decide)).trans e.fields.entry
  have off := (argKeep e ch 64 (by decide)).trans e.fields.destination
  have h0 := keep16 e h
  have g0 := ch.2.1 _ _ (e.stack 16 (by decide)).1
  have h1 := keep24 e h
  have g1 := ch.2.1 _ _ (e.stack 24 (by decide)).1
  have ir := ch.2.1 _ _ (e.inputR 24 (by decide))
  have sr := ch.2.1 _ _ (e.inputR 64 (by decide))
  have comm : word (position q) + ptr s = ptr s + word (position q) := BitVec.add_comm ..
  simp [State.spAligned,stack,word,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im data off h0 g0 h1 g1 ir sr comm
  let path := reloadPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+84) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = indexed b s q ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .x3 = word q.head ∧ (roll b t path).readReg64 .x4 = row (ptr s) q := by
    simp [path,reloadPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,data,off,h0,g0,h1,g1,ir,sr,comm,row]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (reloadPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,reloadPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,data,off,h0,g0,h1,g1,ir,sr,comm,row]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide),keepReg i hi 14#5 (by decide),keepReg i hi 15#5 (by decide),
      path,reloadPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,data,off,h0,g0,h1,g1,ir,sr,comm,row]


end Libp2p.McPut.ARM64
