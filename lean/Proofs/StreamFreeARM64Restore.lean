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

theorem restoreRun (e : CallBoundary b s q) (d : Live s t (b+52)) (mem : t.mem = released b s q) :
    ∃ u, Part b s q (restorePath) t u ∧ Live s u (if word (right q) = 0 then b+136 else b+124) ∧ u.mem = retired b s q ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.readReg64 .x2 = word (right q) ∧ Stable (Rest s q) (saved s) (retired b s q) := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have h : Stable (Rest s q) (saved s) (released b s q) := afterRelease e
  have ch := allChanges h
  have im := loaded e ch
  have stk16 := keep16 e h
  have sr16 := ch.2.1 _ _ (e.stack 16 (by decide)).1
  have stk24 := keep24 e h
  have sr24 := ch.2.1 _ _ (e.stack 24 (by decide)).1
  have v0 := (show Memory.read64 (released b s q) (arg s) = slot q from by simpa [word] using (argKeep e ch 0 (by decide)).trans (by simpa [word] using e.fields.stream : s.mem.read64 (arg s+word 0) = slot q))
  have r0 := ch.2.1 _ _ (e.inputR 0 (by decide))
  have v64 := (argKeep e ch 64 (by decide)).trans e.fields.savedFlags
  have r64 := ch.2.1 _ _ (e.inputR 64 (by decide))
  have fit : q.reset.slot+24+8 ≤ q.extent := by have := e.valid.slotFit; omega
  have wslot24eq : ptr s+slot q+24 = ptr s + word (q.reset.slot+24) := by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  have w : s.mem.canWrite (ptr s+slot q+24) 8 = true := by rw [wslot24eq]; exact grantWord e _ fit
  have wslot24 := (ch.2.2.1 _ _).trans w
  have h := stateWord (v:=q.reset.flags) h _ fit wslot24eq
  have ch := allChanges h
  have wslot24im := loaded e ch
  have v72 := (argKeep e ch 72 (by decide)).trans e.fields.savedTail
  have r72 := ch.2.1 _ _ (e.inputR 72 (by decide))
  have fit : q.reset.slot+96+8 ≤ q.extent := by have := e.valid.slotFit; omega
  have wslot96eq : ptr s+slot q+96 = ptr s + word (q.reset.slot+96) := by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  have w : s.mem.canWrite (ptr s+slot q+96) 8 = true := by rw [wslot96eq]; exact grantWord e _ fit
  have wslot96 := (ch.2.2.1 _ _).trans w
  have h := stateWord (v:=q.tail) h _ fit wslot96eq
  have ch := allChanges h
  have wslot96im := loaded e ch
  have v80 := (argKeep e ch 80 (by decide)).trans e.fields.savedBytes
  have r80 := ch.2.1 _ _ (e.inputR 80 (by decide))
  have fit : q.reset.slot+104+8 ≤ q.extent := by have := e.valid.slotFit; omega
  have wslot104eq : ptr s+slot q+104 = ptr s + word (q.reset.slot+104) := by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  have w : s.mem.canWrite (ptr s+slot q+104) 8 = true := by rw [wslot104eq]; exact grantWord e _ fit
  have wslot104 := (ch.2.2.1 _ _).trans w
  have h := stateWord (v:=q.bytes) h _ fit wslot104eq
  have ch := allChanges h
  have wslot104im := loaded e ch
  have v88 := (argKeep e ch 88 (by decide)).trans e.fields.generation
  have r88 := ch.2.1 _ _ (e.inputR 88 (by decide))
  have fit : q.reset.slot+8 ≤ q.extent := by have := e.valid.slotFit; omega
  have wslot0eq : ptr s+slot q = ptr s + word (q.reset.slot) := by rfl
  have w : s.mem.canWrite (ptr s+slot q) 8 = true := by rw [wslot0eq]; exact grantWord e _ fit
  have wslot0 := (ch.2.2.1 _ _).trans w
  have h := stateWord (v:=q.generation) h _ fit wslot0eq
  have ch := allChanges h
  have wslot0im := loaded e ch
  have v40 := (argKeep e ch 40 (by decide)).trans e.fields.predecessor
  have r40 := ch.2.1 _ _ (e.inputR 40 (by decide))
  have v96 := (argKeep e ch 96 (by decide)).trans e.fields.after
  have r96 := ch.2.1 _ _ (e.inputR 96 (by decide))
  have fit : (left q)+8 ≤ q.extent := by have := e.valid.leftFit; omega
  have wleft0eq : ptr s+word (left q) = ptr s + word ((left q)) := by rfl
  have w : s.mem.canWrite (ptr s+word (left q)) 8 = true := by rw [wleft0eq]; exact grantWord e _ fit
  have wleft0 := (ch.2.2.1 _ _).trans w
  have h := stateWord (v:=q.next) h _ fit wleft0eq
  have ch := allChanges h
  have wleft0im := loaded e ch
  have v48 := (argKeep e ch 48 (by decide)).trans e.fields.successor
  have r48 := ch.2.1 _ _ (e.inputR 48 (by decide))
  have final : Stable (Rest s q) (saved s) (retired b s q) := by
    exact h
  simp [disconnect,readiness,State.spAligned,stack,word,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im stk16 sr16 stk24 sr24 v0 r0 v64 r64 wslot24 wslot24im v72 r72 wslot96 wslot96im v80 r80 wslot104 wslot104im v88 r88 wslot0 wslot0im v40 r40 v96 r96 wleft0 wleft0im v48 r48
  let path := restorePath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (if word (right q) = 0 then b+136 else b+124) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = retired b s q ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .x2 = word (right q) := by
    by_cases branch : BitVec.ofNat 64 (right q) = 0#64 <;> simp [path,restorePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,stk16,sr16,stk24,sr24,v0,r0,v64,r64,wslot24,wslot24im,v72,r72,wslot96,wslot96im,v80,r80,wslot104,wslot104im,v88,r88,wslot0,wslot0im,v40,r40,v96,r96,wleft0,wleft0im,v48,r48,disconnect,readiness,OnStreamClose.ARM64.compare_z,retired,retire,branch]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,?_⟩
  · unfold Part
    rw [← show trace b t (restorePath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    by_cases branch : BitVec.ofNat 64 (right q) = 0#64 <;> simp [ambient,path,restorePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,stk16,sr16,stk24,sr24,v0,r0,v64,r64,wslot24,wslot24im,v72,r72,wslot96,wslot96im,v80,r80,wslot104,wslot104im,v88,r88,wslot0,wslot0im,v40,r40,v96,r96,wleft0,wleft0im,v48,r48,disconnect,readiness,OnStreamClose.ARM64.compare_z,retired,retire,branch]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    by_cases branch : BitVec.ofNat 64 (right q) = 0#64 <;> simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide),keepReg i hi 14#5 (by decide),keepReg i hi 15#5 (by decide),
      path,restorePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,stk16,sr16,stk24,sr24,v0,r0,v64,r64,wslot24,wslot24im,v72,r72,wslot96,wslot96im,v80,r80,wslot104,wslot104im,v88,r88,wslot0,wslot0im,v40,r40,v96,r96,wleft0,wleft0im,v48,r48,disconnect,readiness,OnStreamClose.ARM64.compare_z,retired,retire,branch]

  · exact ⟨args.1,args.2.1,args.2.2.1,args.2.2.2,final⟩

end Libp2p.StreamFree.ARM64
