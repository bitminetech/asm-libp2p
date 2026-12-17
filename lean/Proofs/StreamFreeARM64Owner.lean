import Proofs.StreamFreeARM64Record
namespace Libp2p.StreamFree.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

theorem ownerRun (e : CallBoundary b s q) (d : Live s t (b+136)) (mem : t.mem = unlinked b s q)
    (prior : Stable (Rest s q) (saved s) (unlinked b s q)) (st : ptr t = ptr s) (input : arg t = arg s) :
    ∃ u, Part b s q (ownerPath) t u ∧ Live s u (if word (gossip q) = 0 then b+260 else b+204) ∧ u.mem = detached b s q ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.readReg64 .x2 = word (gossip q) ∧ u.readReg64 .x4 = index q ∧ u.readReg64 .x5 = -1 ∧ Stable (Rest s q) (saved s) (detached b s q) := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have h : Stable (Rest s q) (saved s) (unlinked b s q) := prior
  have ch := allChanges h
  have im := loaded e ch
  have v32 := (argKeep e ch 32 (by decide)).trans e.fields.connection
  have r32 := ch.2.1 _ _ (e.inputR 32 (by decide))
  have v112 := (argKeep e ch 112 (by decide)).trans e.fields.count
  have r112 := ch.2.1 _ _ (e.inputR 112 (by decide))
  have fit : (conn q)+1528+8 ≤ q.extent := by have := e.valid.connFit; omega
  have wconn1528eq : ptr s+word (conn q)+1528 = ptr s + word ((conn q)+1528) := by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  have w : s.mem.canWrite (ptr s+word (conn q)+1528) 8 = true := by rw [wconn1528eq]; exact grantWord e _ fit
  have wconn1528 := (ch.2.2.1 _ _).trans w
  have h := stateWord (v:=q.live-1) h _ fit wconn1528eq
  have ch := allChanges h
  have wconn1528im := loaded e ch
  have v24 := (argKeep e ch 24 (by decide)).trans e.fields.number
  have r24 := ch.2.1 _ _ (e.inputR 24 (by decide))
  have v120 := (argKeep e ch 120 (by decide)).trans e.fields.drain
  have r120 := ch.2.1 _ _ (e.inputR 120 (by decide))
  have fit : (conn q)+1544+8 ≤ q.extent := by have := e.valid.connFit; omega
  have wconn1544eq : ptr s+word (conn q)+1544 = ptr s + word ((conn q)+1544) := by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  have w : s.mem.canWrite (ptr s+word (conn q)+1544) 8 = true := by rw [wconn1544eq]; exact grantWord e _ fit
  have wconn1544 := (ch.2.2.1 _ _).trans w
  have h := stateWord (v:=disconnect q q.cursor) h _ fit wconn1544eq
  have ch := allChanges h
  have wconn1544im := loaded e ch
  have v128 := (argKeep e ch 128 (by decide)).trans e.fields.frame
  have r128 := ch.2.1 _ _ (e.inputR 128 (by decide))
  have fit : (conn q)+1464+8 ≤ q.extent := by have := e.valid.connFit; omega
  have wconn1464eq : ptr s+word (conn q)+1464 = ptr s + word ((conn q)+1464) := by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  have w : s.mem.canWrite (ptr s+word (conn q)+1464) 8 = true := by rw [wconn1464eq]; exact grantWord e _ fit
  have wconn1464 := (ch.2.2.1 _ _).trans w
  have h := stateWord (v:=disconnect q q.current) h _ fit wconn1464eq
  have ch := allChanges h
  have wconn1464im := loaded e ch
  have v56 := (argKeep e ch 56 (by decide)).trans e.fields.row
  have r56 := ch.2.1 _ _ (e.inputR 56 (by decide))
  have final : Stable (Rest s q) (saved s) (detached b s q) := by
    exact h
  simp [disconnect,readiness,State.spAligned,stack,word,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im st input v32 r32 v112 r112 wconn1528 wconn1528im v24 r24 v120 r120 wconn1544 wconn1544im v128 r128 wconn1464 wconn1464im v56 r56
  let path := ownerPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (if word (gossip q) = 0 then b+260 else b+204) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = detached b s q ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .x2 = word (gossip q) ∧ (roll b t path).readReg64 .x4 = index q ∧ (roll b t path).readReg64 .x5 = -1 := by
    by_cases branch : BitVec.ofNat 64 (gossip q) = 0#64 <;> simp [path,ownerPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,st,input,v32,r32,v112,r112,wconn1528,wconn1528im,v24,r24,v120,r120,wconn1544,wconn1544im,v128,r128,wconn1464,wconn1464im,v56,r56,disconnect,readiness,OnStreamClose.ARM64.compare_z,detached,detach,branch]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,?_⟩
  · unfold Part
    rw [← show trace b t (ownerPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    by_cases branch : BitVec.ofNat 64 (gossip q) = 0#64 <;> simp [ambient,path,ownerPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,st,input,v32,r32,v112,r112,wconn1528,wconn1528im,v24,r24,v120,r120,wconn1544,wconn1544im,v128,r128,wconn1464,wconn1464im,v56,r56,disconnect,readiness,OnStreamClose.ARM64.compare_z,detached,detach,branch]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    by_cases branch : BitVec.ofNat 64 (gossip q) = 0#64 <;> simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide),keepReg i hi 14#5 (by decide),keepReg i hi 15#5 (by decide),
      path,ownerPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,st,input,v32,r32,v112,r112,wconn1528,wconn1528im,v24,r24,v120,r120,wconn1544,wconn1544im,v128,r128,wconn1464,wconn1464im,v56,r56,disconnect,readiness,OnStreamClose.ARM64.compare_z,detached,detach,branch]

  · exact ⟨args.1,args.2.1,args.2.2.1,args.2.2.2.1,args.2.2.2.2.1,args.2.2.2.2.2,final⟩

end Libp2p.StreamFree.ARM64
