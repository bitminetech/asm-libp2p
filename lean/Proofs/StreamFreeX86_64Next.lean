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

theorem nextRun (e : Boundary r b s q) (d : Live s t (b+123)) (mem : t.mem = retired b s q)
    (prior : Stable (Rest s q) (saved s) (retired b s q)) (st : ptr t = ptr s) (input : arg t = arg s)
    (dest : t.regs.rdx = word (right q)) (more : word (right q) ≠ 0) :
    ∃ u, Part r b s q (nextPath) t u ∧ Live s u (b+133) ∧ u.mem = unlinked b s q ∧ ptr u = ptr s ∧ arg u = arg s ∧ Stable (Rest s q) (saved s) (unlinked b s q) := by
  have regs := d.regs
  unfold Kept at regs
  have h : Stable (Rest s q) (saved s) (retired b s q) := prior
  have ch := allChanges h
  have im := loaded e ch
  have v104 := (argKeep e ch 104 (by decide)).trans e.fields.before
  have r104 := (e.inputR 104 (by decide))
  have fit : (right q)+8 ≤ q.extent := by have := e.valid.rightFit; omega
  have wright0eq : ptr s+word (right q) = ptr s + word ((right q)) := by rfl
  have w : r.write (ptr s+word (right q)) 8 := by rw [wright0eq]; exact grantWord e _ fit
  have wright0 := w
  have h := stateWord (v:=q.prev) h _ fit wright0eq
  have ch := allChanges h
  have wright0im := loaded e ch
  have final : Stable (Rest s q) (saved s) (unlinked b s q) := by
    simpa only [unlinked,unlink,if_neg more] using h
  have comm (v : Word) : v + ptr s = ptr s + v := BitVec.add_comm ..
  simp [disconnect,readiness,word,read,write,ptr,arg,link,BitVec.add_assoc] at im st input dest more v104 r104 wright0 wright0im comm
  let path := nextPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+133) ∧ (roll t path).mem = unlinked b s q ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s := by
    simp [path,nextPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,link,word,regs,
      im,st,input,dest,more,v104,r104,wright0,wright0im,comm,disconnect,readiness,eqFlag,unlinked,unlink,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      show Value.trunc .d 0#64 = 0#64 by decide,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest.1,rest.2.1,rest.2.2.1,rest.2.2.2,final⟩
  unfold Part
  rw [← show trace t (nextPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.StreamFree.X86_64
