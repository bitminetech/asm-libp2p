import Proofs.McPutX86_64Loop
namespace Libp2p.McPut.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


theorem checkHead (e : Boundary r b s q) (d : Live s t (b+190)) (mem : t.mem = cleared b s q q.tx)
    (st : ptr t = ptr s) (head : t.regs.rcx = word q.head) :
    ∃ u, Part r b s q (testPath) t u ∧ Live s u (if wraps q then b+203 else b+205) ∧ u.mem = cleared b s q q.tx ∧ ptr u = ptr s ∧ u.regs.rcx = word q.head+1 := by
  have regs := d.regs
  unfold Kept at regs
  have h := clearedPlan e (Nat.le_refl _)
  have ch := allChanges (h.rest e)
  have im := loaded e ch
  have cap := (h.header e 1400 (by decide)).trans e.fields.capacity
  have cr := (e.stateRights 1400 (by have := e.valid.header;omega)).1
  have testWrap : (q.head + 1) % 18446744073709551616 <
      q.capacity % 18446744073709551616 ↔ ¬ wraps q :=
    by have := e.valid.head; have lim : q.capacity ≤ 1048576 := e.valid.layout.countBound; unfold wraps; omega
  simp [word,read,write,ptr,arg,link,BitVec.add_assoc] at im st head cap cr
  let path := testPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if wraps q then b+203 else b+205) ∧ (roll t path).mem = cleared b s q q.tx ∧ ptr (roll t path) = ptr s ∧ (roll t path).regs.rcx = word q.head+1 := by
    by_cases hw : wraps q <;> simp [hw,path,testPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,link,word,regs,
      im,st,head,cap,cr,testWrap,below,BitVec.lt_def,e.cExit,show canonical (b+205#64) = true from e.cExit,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      show Value.trunc .d 0#64 = 0#64 by decide,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,link,word]
    all_goals try simp [hw,testWrap,e.cExit]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (testPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem wrapHead (e : Boundary r b s q) (d : Live s t (b+203)) (mem : t.mem = cleared b s q q.tx) (st : ptr t = ptr s) :
    ∃ u, Part r b s q (wrapPath) t u ∧ Live s u (b+205) ∧ u.mem = cleared b s q q.tx ∧ ptr u = ptr s ∧ u.regs.rcx = 0 := by
  have regs := d.regs
  unfold Kept at regs
  have im := loaded e (allChanges ((clearedPlan e (Nat.le_refl _)).rest e))
  simp [word,read,write,ptr,arg,link,BitVec.add_assoc] at st im
  let path := wrapPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+205) ∧ (roll t path).mem = cleared b s q q.tx ∧ ptr (roll t path) = ptr s ∧ (roll t path).regs.rcx = 0 := by
    simp [path,wrapPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,link,word,regs,
      st,im,OnStreamClose.X86_64.zero,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      show Value.trunc .d 0#64 = 0#64 by decide,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (wrapPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.McPut.X86_64
