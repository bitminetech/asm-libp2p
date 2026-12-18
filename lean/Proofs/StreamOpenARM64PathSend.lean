import Proofs.StreamOpenARM64Ranges
namespace Libp2p.StreamOpen.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)



theorem stepSend (e : CallBoundary b s q) (d : Live s t (b+132))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m)
    (nz : slot q ≠ 0) (h0 : t.readReg64 .x0 = ptr s) (h3 : t.readReg64 .x3 = ptr s+slot q) (h4 : t.readReg64 .x4 = arg s) :
    ∃ v, Part b s q sendPath t v ∧ Live s v (b-70608) ∧
      v.mem = (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 m (ptr s+slot q+352) (q.target)) (ptr s+slot q+48) (q.tag)) (ptr s+slot q+288) (q.list)) (ptr s+slot q+296) (q.count)) (frame s+56) (19)) ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x1 = (frame s+48) ∧ v.readReg64 .x2 = (b-80792) ∧ v.readReg64 .lr = (b+184) := by
  have im := loaded e (allChanges st)
  have fp := d.fp
  have align := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have g1 := (allChanges st).2.1 _ _ (e.inputR 8 (by decide))
  have v1 := (headerRead e st 8 (by decide)).trans e.fields.target
  have g2 := ((allChanges st).2.2.1 _ _).trans ((slotAccess e nz 352 (by decide)).2)
  have st1 := st.word (p:=ptr s+slot q+352) (v:=q.target) (fun _ h => .inr (.inl (slotWithin (s:=s) e.valid nz 352 (by decide) h)))
  have im2 := loaded e (allChanges st1)
  have g3 := (allChanges st1).2.1 _ _ (e.inputR 16 (by decide))
  have v3 := (headerRead e st1 16 (by decide)).trans e.fields.tag
  have g4 := ((allChanges st1).2.2.1 _ _).trans ((slotAccess e nz 48 (by decide)).2)
  have st2 := st1.word (p:=ptr s+slot q+48) (v:=q.tag) (fun _ h => .inr (.inl (slotWithin (s:=s) e.valid nz 48 (by decide) h)))
  have im4 := loaded e (allChanges st2)
  have g5 := (allChanges st2).2.1 _ _ (e.inputR 24 (by decide))
  have v5 := (headerRead e st2 24 (by decide)).trans e.fields.proposals
  have g6 := ((allChanges st2).2.2.1 _ _).trans ((slotAccess e nz 288 (by decide)).2)
  have st3 := st2.word (p:=ptr s+slot q+288) (v:=q.list) (fun _ h => .inr (.inl (slotWithin (s:=s) e.valid nz 288 (by decide) h)))
  have im6 := loaded e (allChanges st3)
  have g7 := (allChanges st3).2.1 _ _ (e.inputR 32 (by decide))
  have v7 := (headerRead e st3 32 (by decide)).trans e.fields.count
  have g8 := ((allChanges st3).2.2.1 _ _).trans ((slotAccess e nz 296 (by decide)).2)
  have st4 := st3.word (p:=ptr s+slot q+296) (v:=q.count) (fun _ h => .inr (.inl (slotWithin (s:=s) e.valid nz 296 (by decide) h)))
  have im8 := loaded e (allChanges st4)
  have g9 := ((allChanges st4).2.2.1 _ _).trans ((e.stack 56 (by decide)).2)
  have st5 := st4.word (p:=frame s+56) (v:=19) (fun _ h => .inl (by have key : frame s+56 = frame s+48+word 8 := (by unfold word; bv_omega); rw [key] at h; exact subrange 8 (by decide) h))
  have im9 := loaded e (allChanges st5)
  simp [word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at g1 v1 g2 im2 g3 v3 g4 im4 g5 v5 g6 im6 g7 v7 g8 im8 g9 im9 fp align im h0 h3 h4
  let v := roll b t sendPath
  have test : Located b t sendPath ∧ trace b t sendPath = sendPath.map (event b s q) ∧
      v.pc = (b-70608) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 m (ptr s+slot q+352) (q.target)) (ptr s+slot q+48) (q.tag)) (ptr s+slot q+288) (q.list)) (ptr s+slot q+296) (q.count)) (frame s+56) (19)) ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x1 = (frame s+48) ∧ v.readReg64 .x2 = (b-80792) ∧ v.readReg64 .lr = (b+184) := by
    simp [v,sendPath,d.pc,d.running,d.sp,mem,g1,v1,g2,im2,g3,v3,g4,im4,g5,v5,g6,im6,g7,v7,g8,im8,g9,im9,fp,align,im,h0,h3,h4,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · rw [← d.env]; simp [ambient,v,sendPath,d.pc,d.running,d.sp,mem,g1,v1,g2,im2,g3,v3,g4,im4,g5,v5,g6,im6,g7,v7,g8,im8,g9,im9,fp,align,im,h0,h3,h4,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    rw [← d.regs i hi ha hb hc]; simp [ha,hb,hc,ne 1#5 (by decide),ne 2#5 (by decide),ne 5#5 (by decide),v,sendPath,d.pc,d.running,d.sp,mem,g1,v1,g2,im2,g3,v3,g4,im4,g5,v5,g6,im6,g7,v7,g8,im8,g9,im9,fp,align,im,h0,h3,h4,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.StreamOpen.ARM64
