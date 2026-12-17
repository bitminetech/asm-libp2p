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

theorem gossipRun (e : Boundary r b s q) (d : Live s t (b+214)) (mem : t.mem = detached b s q)
    (prior : Stable (Rest s q) (saved s) (detached b s q)) (st : ptr t = ptr s) (input : arg t = arg s)
    (dest : t.regs.rdx = word (gossip q)) (more : word (gossip q) ≠ 0)
    (num : t.regs.r8 = index q) (noneVal : t.regs.r9 = -1) :
    ∃ u, Part r b s q (gossipPath) t u ∧ Live s u (b+275) ∧ u.mem = result b s q ∧ ptr u = ptr s ∧ arg u = arg s ∧ Stable (Rest s q) (saved s) (result b s q) := by
  have regs := d.regs
  unfold Kept at regs
  have h : Stable (Rest s q) (saved s) (detached b s q) := prior
  have ch := allChanges h
  have im := loaded e ch
  have v136 := (argKeep e ch 136 (by decide)).trans (e.fields.outbound more)
  have r136 := (e.inputR 136 (by decide))
  have v152 := (argKeep e ch 152 (by decide)).trans (e.fields.ready more)
  have r152 := (e.inputR 152 (by decide))
  have fit : (gossip q)+80+8 ≤ q.extent := by have := e.valid.gossipFit; omega
  have wgossip80eq : ptr s+word (gossip q)+80 = ptr s + word ((gossip q)+80) := by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  have w : r.write (ptr s+word (gossip q)+80) 8 := by rw [wgossip80eq]; exact grantWord e _ fit
  have wgossip80 := w
  have h := stateWord (v:=disconnect q q.outbound) h _ fit wgossip80eq
  have ch := allChanges h
  have wgossip80im := loaded e ch
  have fit : (gossip q)+72+8 ≤ q.extent := by have := e.valid.gossipFit; omega
  have wgossip72eq : ptr s+word (gossip q)+72 = ptr s + word ((gossip q)+72) := by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  have w : r.write (ptr s+word (gossip q)+72) 8 := by rw [wgossip72eq]; exact grantWord e _ fit
  have wgossip72 := w
  have h := stateWord (v:=readiness q) h _ fit wgossip72eq
  have ch := allChanges h
  have wgossip72im := loaded e ch
  have v144 := (argKeep e ch 144 (by decide)).trans (e.fields.inbound more)
  have r144 := (e.inputR 144 (by decide))
  have fit : (gossip q)+88+8 ≤ q.extent := by have := e.valid.gossipFit; omega
  have wgossip88eq : ptr s+word (gossip q)+88 = ptr s + word ((gossip q)+88) := by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  have w : r.write (ptr s+word (gossip q)+88) 8 := by rw [wgossip88eq]; exact grantWord e _ fit
  have wgossip88 := w
  have h := stateWord (v:=disconnect q q.inbound) h _ fit wgossip88eq
  have ch := allChanges h
  have wgossip88im := loaded e ch
  have final : Stable (Rest s q) (saved s) (result b s q) := by
    unfold result reference
    rw [if_neg more]
    exact h
  have sameResult : result b s q = leave write (ptr s) q (detached b s q) := by unfold result reference; rw [if_neg more]; rfl
  have comm (v : Word) : v + ptr s = ptr s + v := BitVec.add_comm ..
  simp [disconnect,readiness,word,read,write,ptr,arg,link,BitVec.add_assoc] at im st input dest more num noneVal v136 r136 v152 r152 wgossip80 wgossip80im wgossip72 wgossip72im v144 r144 wgossip88 wgossip88im comm
  let path := gossipPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+275) ∧ (roll t path).mem = result b s q ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s := by
    simp [path,gossipPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,link,word,regs,
      im,st,input,dest,more,num,noneVal,v136,r136,v152,r152,wgossip80,wgossip80im,wgossip72,wgossip72im,v144,r144,wgossip88,wgossip88im,comm,disconnect,readiness,eqFlag,sameResult,leave,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      show Value.trunc .d 0#64 = 0#64 by decide,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest.1,rest.2.1,rest.2.2.1,rest.2.2.2,final⟩
  unfold Part
  rw [← show trace t (gossipPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.StreamFree.X86_64
