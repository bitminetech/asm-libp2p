import Proofs.ScoreDuplicateX86_64Start
namespace Libp2p.ScoreDuplicate.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1100000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


def Held (s u : Cpu) := Kept s u

def Calling (s t : Cpu) (pc : Val) :=
  t.rip = pc ∧ t.ms = none ∧ t.regs.rsp = link s ∧ Kept s t

theorem deliverArgs (e : Boundary r b s q) (d : Live s t (b+122)) (mem : t.mem = prepared s q 0) (p : ptr t = ptr s) (src : arg t = frame s+24) :
    ∃ u, Part r b s q (deliverPath) t u ∧ Calling s u (b-240) ∧ u.mem = accepted b s q ∧ ptr u = ptr s ∧ arg u = frame s+24 := by
  have regs := d.regs
  unfold Kept at regs
  have im := loaded e (allChanges (restStack (preparedSafe s q 0) q))
  have gl := e.linkW
  have ca : canonical (b-240#64) = true := e.cOk
  simp [BitVec.sub_eq_add_neg] at ca
  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at p src im gl
  let path := deliverPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Calling s (roll t path) (b-240) ∧ (roll t path).mem = accepted b s q ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = frame s+24 := by
    simp [path,deliverPath,Calling,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      p,src,im,gl,accepted,ca,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
    all_goals try simp [BitVec.sub_eq_add_neg,ca]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (deliverPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem deliverCall (e : Boundary r b s q) (d : Live s t (b+122)) (mem : t.mem = prepared s q 0) (p : ptr t = ptr s) (src : arg t = frame s+24) :
    ∃ u, Part r b s q deliverPath t u ∧ Held s u ∧
      AtCall s u (b-240) (b+127) (ptr s) (frame s+24) (accepted b s q) := by
  obtain ⟨u,part,h,memory,state,input⟩ := deliverArgs e d mem p src
  have back : ret u = b+127 := by
    rw [ret,memory,h.2.2.1]
    exact stored _ _ _
  have ctr : u.mxcsr = s.mxcsr := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨u,part,h.2.2.2,⟨h.1,h.2.1,h.2.2.1,back,state,input,memory,ctr⟩⟩

theorem invalidArgs (e : Boundary r b s q) (d : Live s t (b+153)) (mem : t.mem = prepared s q 1) (p : ptr t = ptr s) (src : arg t = frame s+24) :
    ∃ u, Part r b s q (invalidPath) t u ∧ Calling s u (b+15184) ∧ u.mem = rejected b s q ∧ ptr u = ptr s ∧ arg u = frame s+24 := by
  have regs := d.regs
  unfold Kept at regs
  have im := loaded e (allChanges (restStack (preparedSafe s q 1) q))
  have gl := e.linkW
  have ca : canonical (b+15184#64) = true := e.cBad
  simp [BitVec.sub_eq_add_neg] at ca
  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at p src im gl
  let path := invalidPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Calling s (roll t path) (b+15184) ∧ (roll t path).mem = rejected b s q ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = frame s+24 := by
    simp [path,invalidPath,Calling,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      p,src,im,gl,rejected,ca,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
    all_goals try simp [BitVec.sub_eq_add_neg,ca]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (invalidPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem invalidCall (e : Boundary r b s q) (d : Live s t (b+153)) (mem : t.mem = prepared s q 1) (p : ptr t = ptr s) (src : arg t = frame s+24) :
    ∃ u, Part r b s q invalidPath t u ∧ Held s u ∧
      AtCall s u (b+15184) (b+158) (ptr s) (frame s+24) (rejected b s q) := by
  obtain ⟨u,part,h,memory,state,input⟩ := invalidArgs e d mem p src
  have back : ret u = b+158 := by
    rw [ret,memory,h.2.2.1]
    exact stored _ _ _
  have ctr : u.mxcsr = s.mxcsr := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨u,part,h.2.2.2,⟨h.1,h.2.1,h.2.2.1,back,state,input,memory,ctr⟩⟩


end Libp2p.ScoreDuplicate.X86_64
