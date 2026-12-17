import Proofs.SeenAddARM64Start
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

theorem argKeep (e : CallBoundary b s q) (st : Stable (owned s q) s.mem m)
    (n : Nat) (h : n+8 ≤ 120) :
    Memory.read64 m (arg s+word n) = Memory.read64 s.mem (arg s+word n) := by
  refine st.read64 ?_
  exact fun j hj w => (e.separate _ w).2.1 (subrange n h ⟨⟨j,hj⟩,rfl⟩)

theorem offsetKeep (e : CallBoundary b s q) (st : Stable (owned s q) s.mem m) :
    Memory.read64 m (arg s) = word q.index := by
  have h := argKeep e st 0 (by decide)
  simp only [show word 0 = 0#64 from rfl,BitVec.add_zero] at h
  exact h.trans e.fields.offset

theorem dropCall (e : CallBoundary b s q) (d : Live s t (b+36)) (mem : t.mem = ins s) (state : ptr t = ptr s) (input : arg t = arg s) :
    ∃ u, Part b s q (dropPath) t u ∧ Live s u (b+46144) ∧ u.mem = ins s ∧ ptr u = indexBase (ptr s) q ∧ arg u = arg s+32 ∧ u.readReg64 .lr = b+64 ∧ out u = table (ptr s) q ∧ u.readReg64 .x3 = ptr s+1536 := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have hh : Stable (Rest s q) (ins s) (ins s) := Stable.refl _ _
  have ch := allChanges hh
  have im := loaded e ch
  have off := offsetKeep e ch
  have ir := e.inputR 0 (by decide)
  have ar := ch.2.1 _ _ ir
  have tb : Memory.read64 (ins s) (ptr s+1368) = word q.entries := by
    refine Eq.trans ((insAll s).read64 ?_) e.fields.table
    exact fun j hj g => e.stackApart _ g (subrange 1368 (by have := e.valid.header;omega : 1368+8 ≤ q.extent) ⟨⟨j,hj⟩,rfl⟩)
  have wr := ch.2.1 _ _ (e.stateRights 1368 (by have := e.valid.header;omega)).1

  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im off ir ar state input tb wr
  let path := dropPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+46144) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = ins s ∧ ptr (roll b t path) = indexBase (ptr s) q ∧ arg (roll b t path) = arg s+32 ∧ (roll b t path).readReg64 .lr = b+64 ∧ out (roll b t path) = table (ptr s) q ∧ (roll b t path).readReg64 .x3 = ptr s+1536 := by
    simp [path,dropPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,off,ir,ar,state,input,tb,wr,indexBase,table]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (dropPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,dropPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,off,ir,ar,state,input,tb,wr,indexBase,table]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide),keepReg i hi 14#5 (by decide),keepReg i hi 15#5 (by decide),
      path,dropPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,off,ir,ar,state,input,tb,wr,indexBase,table]

theorem indexCall (e : CallBoundary b s q) (d : Live s t (b+64)) (mem : t.mem = removed b s q)
    (h : Stable (Rest s q) (ins s) (removed b s q)) :
    ∃ u, Part b s q (indexPath) t u ∧ Live s u (b-720) ∧ u.mem = removed b s q ∧ ptr u = indexBase (ptr s) q ∧ arg u = arg s+8 ∧ u.readReg64 .lr = b+88 := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have ch := allChanges h
  have im := loaded e ch
  have off := offsetKeep e ch
  have ir := e.inputR 0 (by decide)
  have ar := ch.2.1 _ _ ir
  have in0 := keep16 e h
  have rr0 := ch.2.1 _ _ (e.stack 16 (by decide)).1
  have in1 := keep24 e h
  have rr1 := ch.2.1 _ _ (e.stack 24 (by decide)).1

  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im off ir ar in0 rr0 in1 rr1
  let path := indexPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b-720) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = removed b s q ∧ ptr (roll b t path) = indexBase (ptr s) q ∧ arg (roll b t path) = arg s+8 ∧ (roll b t path).readReg64 .lr = b+88 := by
    simp [path,indexPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,off,ir,ar,in0,rr0,in1,rr1,indexBase,table]
    all_goals try bv_omega
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (indexPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,indexPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,off,ir,ar,in0,rr0,in1,rr1,indexBase,table]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide),keepReg i hi 14#5 (by decide),keepReg i hi 15#5 (by decide),
      path,indexPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,off,ir,ar,in0,rr0,in1,rr1,indexBase,table]


end Libp2p.SeenAdd.ARM64
