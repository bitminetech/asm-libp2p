import Proofs.StreamFreeX86_64Record
namespace Libp2p.StreamFree.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

theorem restoreRun (e : Boundary r b s q) (d : Live s t (b+54)) (mem : t.mem = released b s q) :
    ∃ u, Part r b s q (restorePath) t u ∧ Live s u (if word (right q) = 0 then b+133 else b+123) ∧ u.mem = retired b s q ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rdx = word (right q) ∧ Stable (Rest s q) (saved s) (retired b s q) := by
  have regs := d.regs
  unfold Kept at regs
  have h : Stable (Rest s q) (saved s) (released b s q) := afterRelease e
  have ch := allChanges h
  have im := loaded e ch
  have stk0 := keep0 e h
  have sr0 := (e.stack 0 (by decide)).1
  have stk8 := keep8 e h
  have sr8 := (e.stack 8 (by decide)).1
  have v0 := (show read (released b s q) (arg s) = slot q from by simpa [word] using (argKeep e ch 0 (by decide)).trans (by simpa [word] using e.fields.stream : read s.mem (arg s+word 0) = slot q))
  have r0 := (e.inputR 0 (by decide))
  have v64 := (argKeep e ch 64 (by decide)).trans e.fields.savedFlags
  have r64 := (e.inputR 64 (by decide))
  have fit : q.reset.slot+24+8 ≤ q.extent := by have := e.valid.slotFit; omega
  have wslot24eq : ptr s+slot q+24 = ptr s + word (q.reset.slot+24) := by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  have w : r.write (ptr s+slot q+24) 8 := by rw [wslot24eq]; exact grantWord e _ fit
  have wslot24 := w
  have h := stateWord (v:=q.reset.flags) h _ fit wslot24eq
  have ch := allChanges h
  have wslot24im := loaded e ch
  have v72 := (argKeep e ch 72 (by decide)).trans e.fields.savedTail
  have r72 := (e.inputR 72 (by decide))
  have fit : q.reset.slot+96+8 ≤ q.extent := by have := e.valid.slotFit; omega
  have wslot96eq : ptr s+slot q+96 = ptr s + word (q.reset.slot+96) := by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  have w : r.write (ptr s+slot q+96) 8 := by rw [wslot96eq]; exact grantWord e _ fit
  have wslot96 := w
  have h := stateWord (v:=q.tail) h _ fit wslot96eq
  have ch := allChanges h
  have wslot96im := loaded e ch
  have v80 := (argKeep e ch 80 (by decide)).trans e.fields.savedBytes
  have r80 := (e.inputR 80 (by decide))
  have fit : q.reset.slot+104+8 ≤ q.extent := by have := e.valid.slotFit; omega
  have wslot104eq : ptr s+slot q+104 = ptr s + word (q.reset.slot+104) := by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  have w : r.write (ptr s+slot q+104) 8 := by rw [wslot104eq]; exact grantWord e _ fit
  have wslot104 := w
  have h := stateWord (v:=q.bytes) h _ fit wslot104eq
  have ch := allChanges h
  have wslot104im := loaded e ch
  have v88 := (argKeep e ch 88 (by decide)).trans e.fields.generation
  have r88 := (e.inputR 88 (by decide))
  have fit : q.reset.slot+8 ≤ q.extent := by have := e.valid.slotFit; omega
  have wslot0eq : ptr s+slot q = ptr s + word (q.reset.slot) := by rfl
  have w : r.write (ptr s+slot q) 8 := by rw [wslot0eq]; exact grantWord e _ fit
  have wslot0 := w
  have h := stateWord (v:=q.generation) h _ fit wslot0eq
  have ch := allChanges h
  have wslot0im := loaded e ch
  have v40 := (argKeep e ch 40 (by decide)).trans e.fields.predecessor
  have r40 := (e.inputR 40 (by decide))
  have v96 := (argKeep e ch 96 (by decide)).trans e.fields.after
  have r96 := (e.inputR 96 (by decide))
  have fit : (left q)+8 ≤ q.extent := by have := e.valid.leftFit; omega
  have wleft0eq : ptr s+word (left q) = ptr s + word ((left q)) := by rfl
  have w : r.write (ptr s+word (left q)) 8 := by rw [wleft0eq]; exact grantWord e _ fit
  have wleft0 := w
  have h := stateWord (v:=q.next) h _ fit wleft0eq
  have ch := allChanges h
  have wleft0im := loaded e ch
  have v48 := (argKeep e ch 48 (by decide)).trans e.fields.successor
  have r48 := (e.inputR 48 (by decide))
  have ca := e.cOwner
  have final : Stable (Rest s q) (saved s) (retired b s q) := by
    exact h
  have comm (v : Word) : v + ptr s = ptr s + v := BitVec.add_comm ..
  simp [disconnect,readiness,word,read,write,ptr,arg,link,BitVec.add_assoc] at im stk0 sr0 stk8 sr8 v0 r0 v64 r64 wslot24 wslot24im v72 r72 wslot96 wslot96im v80 r80 wslot104 wslot104im v88 r88 wslot0 wslot0im v40 r40 v96 r96 wleft0 wleft0im v48 r48 ca comm
  let path := restorePath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if word (right q) = 0 then b+133 else b+123) ∧ (roll t path).mem = retired b s q ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s ∧ (roll t path).regs.rdx = word (right q) := by
    by_cases branch : BitVec.ofNat 64 (right q) = 0#64 <;> simp [path,restorePath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,link,word,regs,
      im,stk0,sr0,stk8,sr8,v0,r0,v64,r64,wslot24,wslot24im,v72,r72,wslot96,wslot96im,v80,r80,wslot104,wslot104im,v88,r88,wslot0,wslot0im,v40,r40,v96,r96,wleft0,wleft0im,v48,r48,ca,comm,disconnect,readiness,eqFlag,retired,retire,branch,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      show Value.trunc .d 0#64 = 0#64 by decide,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest.1,rest.2.1,rest.2.2.1,rest.2.2.2.1,rest.2.2.2.2,final⟩
  unfold Part
  rw [← show trace t (restorePath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.StreamFree.X86_64
