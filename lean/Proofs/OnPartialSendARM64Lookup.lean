import Proofs.OnPartialSendARM64Start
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

theorem lookupPeer (e : CallBoundary b s q) (d : Live s t (b+24)) (mem : t.mem = staged s) (p : ptr t = ptr s) (src : arg t = arg s) :
    ∃ u, Part b s q (lookupPath) t u ∧ Live s u (if q.peers.count ≤ index q then b+232 else b+48) ∧ u.mem = staged s ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.readReg64 .x3 = q.handle ∧ u.readReg64 .x4 = peer q := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have cn : (word q.peers.count).toNat = q.peers.count :=
    Nat.mod_eq_of_lt (by have := e.valid.peers.countLimit; omega)
  have pi := peerNat q
  simp [peer] at pi
  have ct := (readFixed e 1336 (by have := e.valid.key.header; omega) (stagedAll s)).trans e.fields.count
  have im := localImage e (stagedAll s)
  have hv : (staged s).read64 (arg s+272) = q.handle := by
    refine Eq.trans ((stagedAll s).read64 ?_) e.fields.handle
    intro j hj g
    exact (e.separate _ (.inl g)).2.1 (subrange 272 (by decide) ⟨⟨j,hj⟩,rfl⟩)
  have hr := (stagedAll s).2.1 _ _ e.handleR
  have cr := (stagedAll s).2.1 _ _ e.countR

  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a ct hr cr hv pi cn im p src
  let path := lookupPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (if q.peers.count ≤ index q then b+232 else b+48) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = staged s ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .x3 = q.handle ∧ (roll b t path).readReg64 .x4 = peer q := by
    by_cases hz : q.peers.count ≤ index q <;> simp [path,lookupPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,ct,hr,cr,hv,pi,Nat.mod_eq_of_lt cn,im,p,src,peer,hz,VarintLength.ARM64.compare_carry]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (lookupPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    by_cases hz : q.peers.count ≤ index q <;> simp [ambient,path,lookupPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,ct,hr,cr,hv,pi,Nat.mod_eq_of_lt cn,im,p,src,peer,hz,VarintLength.ARM64.compare_carry]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    by_cases hz : q.peers.count ≤ index q <;> simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),
      path,lookupPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,ct,hr,cr,hv,pi,Nat.mod_eq_of_lt cn,im,p,src,peer,hz,VarintLength.ARM64.compare_carry]


end Libp2p.OnPartialSend.ARM64
