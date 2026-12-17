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

theorem ownerRun (e : Boundary r b s q) (d : Live s t (b+133)) (mem : t.mem = unlinked b s q)
    (prior : Stable (Rest s q) (saved s) (unlinked b s q)) (st : ptr t = ptr s) (input : arg t = arg s) :
    ∃ u, Part r b s q (ownerPath) t u ∧ Live s u (if word (gossip q) = 0 then b+275 else b+214) ∧ u.mem = detached b s q ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rdx = word (gossip q) ∧ u.regs.r8 = index q ∧ u.regs.r9 = -1 ∧ Stable (Rest s q) (saved s) (detached b s q) := by
  have regs := d.regs
  unfold Kept at regs
  have h : Stable (Rest s q) (saved s) (unlinked b s q) := prior
  have ch := allChanges h
  have im := loaded e ch
  have v32 := (argKeep e ch 32 (by decide)).trans e.fields.connection
  have r32 := (e.inputR 32 (by decide))
  have v112 := (argKeep e ch 112 (by decide)).trans e.fields.count
  have r112 := (e.inputR 112 (by decide))
  have fit : (conn q)+1528+8 ≤ q.extent := by have := e.valid.connFit; omega
  have wconn1528eq : ptr s+word (conn q)+1528 = ptr s + word ((conn q)+1528) := by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  have w : r.write (ptr s+word (conn q)+1528) 8 := by rw [wconn1528eq]; exact grantWord e _ fit
  have wconn1528 := w
  have h := stateWord (v:=q.live-1) h _ fit wconn1528eq
  have ch := allChanges h
  have wconn1528im := loaded e ch
  have v24 := (argKeep e ch 24 (by decide)).trans e.fields.number
  have r24 := (e.inputR 24 (by decide))
  have v120 := (argKeep e ch 120 (by decide)).trans e.fields.drain
  have r120 := (e.inputR 120 (by decide))
  have fit : (conn q)+1544+8 ≤ q.extent := by have := e.valid.connFit; omega
  have wconn1544eq : ptr s+word (conn q)+1544 = ptr s + word ((conn q)+1544) := by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  have w : r.write (ptr s+word (conn q)+1544) 8 := by rw [wconn1544eq]; exact grantWord e _ fit
  have wconn1544 := w
  have h := stateWord (v:=disconnect q q.cursor) h _ fit wconn1544eq
  have ch := allChanges h
  have wconn1544im := loaded e ch
  have v128 := (argKeep e ch 128 (by decide)).trans e.fields.frame
  have r128 := (e.inputR 128 (by decide))
  have fit : (conn q)+1464+8 ≤ q.extent := by have := e.valid.connFit; omega
  have wconn1464eq : ptr s+word (conn q)+1464 = ptr s + word ((conn q)+1464) := by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  have w : r.write (ptr s+word (conn q)+1464) 8 := by rw [wconn1464eq]; exact grantWord e _ fit
  have wconn1464 := w
  have h := stateWord (v:=disconnect q q.current) h _ fit wconn1464eq
  have ch := allChanges h
  have wconn1464im := loaded e ch
  have v56 := (argKeep e ch 56 (by decide)).trans e.fields.row
  have r56 := (e.inputR 56 (by decide))
  have ca := e.cExit
  have final : Stable (Rest s q) (saved s) (detached b s q) := by
    exact h
  have comm (v : Word) : v + ptr s = ptr s + v := BitVec.add_comm ..
  simp [disconnect,readiness,word,read,write,ptr,arg,link,BitVec.add_assoc] at im st input v32 r32 v112 r112 wconn1528 wconn1528im v24 r24 v120 r120 wconn1544 wconn1544im v128 r128 wconn1464 wconn1464im v56 r56 ca comm
  let path := ownerPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if word (gossip q) = 0 then b+275 else b+214) ∧ (roll t path).mem = detached b s q ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s ∧ (roll t path).regs.rdx = word (gossip q) ∧ (roll t path).regs.r8 = index q ∧ (roll t path).regs.r9 = -1 := by
    by_cases branch : BitVec.ofNat 64 (gossip q) = 0#64 <;> simp [path,ownerPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,link,word,regs,
      im,st,input,v32,r32,v112,r112,wconn1528,wconn1528im,v24,r24,v120,r120,wconn1544,wconn1544im,v128,r128,wconn1464,wconn1464im,v56,r56,ca,comm,disconnect,readiness,eqFlag,detached,detach,branch,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      show Value.trunc .d 0#64 = 0#64 by decide,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest.1,rest.2.1,rest.2.2.1,rest.2.2.2.1,rest.2.2.2.2.1,rest.2.2.2.2.2.1,rest.2.2.2.2.2.2,final⟩
  unfold Part
  rw [← show trace t (ownerPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.StreamFree.X86_64
