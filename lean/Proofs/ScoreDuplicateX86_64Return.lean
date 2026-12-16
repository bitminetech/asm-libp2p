import Proofs.ScoreDuplicateX86_64Memory
namespace Libp2p.ScoreDuplicate.X86_64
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



structure Resume (s t : Cpu) (pc : Word) : Prop where
  addr : t.rip = pc
  running : t.ms = none
  sp : t.regs.rsp = frame s
  regs : Retained s t

theorem Live.resume {pc : Word} (h : Live s t pc) : Resume s t pc := by
  have k := h.regs
  unfold Kept at k
  exact ⟨h.pc,h.running,h.sp,by simp [Retained,Vectors,Cpu.getXmm,k]⟩

theorem skip (e : Boundary r b s q) (d : Resume s t (b+127)) (h : Stable (owned s q) s.mem t.mem) :
    ∃ u, Part r b s q resumePath t u ∧ Resume s u (b+208) ∧ u.mem = t.mem ∧ u.mxcsr = t.mxcsr := by
  have im := loaded e h
  have ca : canonical (b+208#64) = true := e.cQuit
  have test : Located b t resumePath ∧ trace t resumePath = resumePath.map (event b s q) ∧
      (∀ o ∈ resumePath.map (event b s q), permits r o) ∧ roll t resumePath = t.setRip (b+208) := by
    simp [resumePath,im,d.addr,d.running,ca,event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
  obtain ⟨loc,tr,ok,step⟩ := test
  refine ⟨roll t resumePath,?_,?_⟩
  · unfold Part
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ ok)
  · rw [step]; exact ⟨⟨rfl,d.running,d.sp,d.regs⟩,rfl,rfl⟩

theorem skipRejected (e : Boundary r b s q) (d : Resume s t (b+158)) (h : Stable (owned s q) s.mem t.mem) :
    ∃ u, Part r b s q skipPath t u ∧ Resume s u (b+208) ∧ u.mem = t.mem ∧ u.mxcsr = t.mxcsr := by
  have im := loaded e h
  have ca : canonical (b+208#64) = true := e.cQuit
  have test : Located b t skipPath ∧ trace t skipPath = skipPath.map (event b s q) ∧
      (∀ o ∈ skipPath.map (event b s q), permits r o) ∧ roll t skipPath = t.setRip (b+208) := by
    simp [skipPath,im,d.addr,d.running,ca,event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
  obtain ⟨loc,tr,ok,step⟩ := test
  refine ⟨roll t skipPath,?_,?_⟩
  · unfold Part
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ ok)
  · rw [step]; exact ⟨⟨rfl,d.running,d.sp,d.regs⟩,rfl,rfl⟩

theorem restore (e : Boundary r b s q) (d : Resume s t (b+208))
    (h : Stable (owned s q) s.mem t.mem) :
    ∃ u, Part r b s q exitPath t u ∧ ABI s u ∧ u.mxcsr = t.mxcsr ∧ u.regs.rax = 0 ∧ u.mem = t.mem := by
  have im := loaded e h
  have link := h.read (p:=s.regs.rsp) (fun _ a w => (e.separate _ w).2.2 a)
  have canonical := e.canonicalRet
  unfold ret at canonical
  have regs := d.regs
  unfold Retained at regs
  have test : Located b t exitPath ∧
      trace t exitPath = exitPath.map (event b s q) ∧
      (∀ o ∈ exitPath.map (event b s q), permits r o) ∧
      ABI s (roll t exitPath) ∧ (roll t exitPath).mxcsr = t.mxcsr ∧ (roll t exitPath).regs.rax = 0 ∧ (roll t exitPath).mem = t.mem := by
    simp [exitPath,ABI,Retained,d.addr,d.running,d.sp,regs,frame,im,link,canonical,e.returnR,
      OnStreamClose.X86_64.zero,BitVec.sub_add_cancel,
      show s.regs.rsp - 72#64 + 80#64 = s.regs.rsp + 8#64 by bv_omega,
      show Value.trunc .d 0#64 = 0#64 by decide,event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
    exact regs.2.2.2.2.2.2.2.2.2
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t exitPath,?_,rest⟩
  unfold Part
  rw [← tr]
  exact loc.run e.code (tr.symm ▸ ok)



end Libp2p.ScoreDuplicate.X86_64
