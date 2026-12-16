import Proofs.StreamNewARM64Connect
namespace Libp2p.StreamNew.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)
theorem backLink (e : CallBoundary b s q) (d : Live s t (b+244))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m) (prev : q.head ≠ -1)
    (x : t.readReg64 .x0 = ptr s)
    (z : t.readReg64 .x3 = index q)
    (v : t.readReg64 .x4 = q.head)
    (f : t.readReg64 .x5 = word q.streams.offset) :
    ∃ u, Part b s q (backPath) t u ∧ Live s u (b+260) ∧ u.mem = Memory.write64 m (ptr s+previous q+120) (index q) ∧
      Stable (Rest s q) (saved s) (Memory.write64 m (ptr s+previous q+120) (index q)) := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := loaded e (allChanges st)
  have hi : (previous q).toNat+120+8 ≤ q.extent := by have := previousRange e.valid prev; omega
  have loc : ptr s + word ((previous q).toNat+120) = ptr s+previous q+120 := by
    simp [word,BitVec.ofNat_add,BitVec.add_assoc]
  have g := (e.stateRights _ hi).2
  rw [loc] at g
  have grant := ((allChanges st).2.2.1 _ _).trans g
  have final : Stable (Rest s q) (saved s) (Memory.write64 m (ptr s+previous q+120) (index q)) := by
    rw [← loc]
    exact st.word (fun _ j => .inr (.inl (subrange _ hi j)))
  simp [previous,State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a x z v f im grant final
  let path := backPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = b+260 ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = Memory.write64 m (ptr s+previous q+120) (index q) ∧
      Stable (Rest s q) (saved s) (Memory.write64 m (ptr s+previous q+120) (index q)) := by
    simp [path,backPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,x,z,v,f,im,grant,final,previous]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (backPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,backPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,x,z,v,f,im,grant,final,previous]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),
      path,backPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,x,z,v,f,im,grant,final,previous]


end Libp2p.StreamNew.ARM64
