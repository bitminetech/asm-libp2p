import Proofs.OnPartialSendARM64Check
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

theorem checkFlags (e : CallBoundary b s q) (d : Live s t (b+88)) (mem : t.mem = staged s) (range : index q < q.peers.count) (p : ptr t = ptr s) (src : arg t = arg s) (ix : t.readReg64 .x4 = peer q)
    (slot : t.readReg64 .x5 = slotOffset q) (addr : t.readReg64 .x7 = peerAddr (ptr s) q) :
    ∃ u, Part b s q (flagsPath) t u ∧ Live s u (if q.flags &&& 64 = 0 then b+232 else b+100) ∧ u.mem = staged s ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.readReg64 .x4 = peer q ∧ u.readReg64 .x5 = slotOffset q := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := localImage e (stagedAll s)
  have gr := (stagedAll s).2.1 _ _ (e.capsR range)
  have flag : Memory.read64 (staged s) (peerAddr (ptr s) q+72) = q.flags := by
    have within : row q + 72 + 8 ≤ q.key.extent := by
      have room := e.valid.peers.inState
      unfold row Peer.stride
      unfold Peer.stride at room
      omega
    refine Eq.trans ?_ (e.fields.capability range)
    rw [rowAddr,show ptr s + word (row q) + 72 = ptr s + word (row q + 72) by rw [word,BitVec.ofNat_add,← BitVec.add_assoc]; rfl]
    exact readFixed e _ within (stagedAll s)

  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a p src ix addr slot im flag gr
  let path := flagsPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (if q.flags &&& 64 = 0 then b+232 else b+100) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = staged s ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .x4 = peer q ∧ (roll b t path).readReg64 .x5 = slotOffset q := by
    by_cases hz : q.flags &&& 64#64 = 0#64 <;> simp [path,flagsPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,p,src,ix,addr,slot,im,flag,gr,hz]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (flagsPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    by_cases hz : q.flags &&& 64#64 = 0#64 <;> simp [ambient,path,flagsPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,p,src,ix,addr,slot,im,flag,gr,hz]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    by_cases hz : q.flags &&& 64#64 = 0#64 <;> simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),
      path,flagsPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,p,src,ix,addr,slot,im,flag,gr,hz]


end Libp2p.OnPartialSend.ARM64
