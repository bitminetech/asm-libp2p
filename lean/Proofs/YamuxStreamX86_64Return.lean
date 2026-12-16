import Proofs.YamuxStreamX86_64Branch
namespace Libp2p.YamuxStream.X86_64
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

theorem stepResumeother (e : Boundary r b s q) (d : Live s t (b+119)) (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m) :
    ∃ u, Part r b s q (resumeOtherPath) t u ∧ Live s u (b+284) ∧ u.mem = m := by
  have regs := d.regs
  unfold Kept at regs
  have im := loaded e (allChanges st)
  have c : canonical (b+284#64) = true := e.c284
  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im
  let path := resumeOtherPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+284) ∧ (roll t path).mem = m := by
    simp [path,resumeOtherPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,c,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (resumeOtherPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem stepResumereset (e : Boundary r b s q) (d : Live s t (b+275)) (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m) :
    ∃ u, Part r b s q (resumeResetPath) t u ∧ Live s u (b+284) ∧ u.mem = m := by
  have regs := d.regs
  unfold Kept at regs
  have im := loaded e (allChanges st)
  have c : canonical (b+284#64) = true := e.c284
  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im
  let path := resumeResetPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+284) ∧ (roll t path).mem = m := by
    simp [path,resumeResetPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,c,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (resumeResetPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem stepReject (e : Boundary r b s q) (d : Live s t (b+277)) (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m) (o : out t = out s) :
    ∃ u, Part r b s q (rejectPath) t u ∧ Live s u (b+284) ∧ u.mem = write m (out s) (-1) := by
  have regs := d.regs
  unfold Kept at regs
  have im := loaded e (allChanges st)
  have g := e.resultRights.2
  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im o g
  let path := rejectPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+284) ∧ (roll t path).mem = write m (out s) (-1) := by
    simp [path,rejectPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,o,g,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (rejectPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem restore (e : Boundary r b s q) (d : Live s t (b+284))
    (h : Stable (owned s q) s.mem t.mem) :
    ∃ u, Part r b s q exitPath t u ∧ Preserved s u ∧ u.regs.rax = 0 ∧ u.mem = t.mem := by
  have im := loaded e h
  have link := h.read (p:=s.regs.rsp) (fun _ a w => (e.separate _ w).2.2 a)
  have canonical := e.canonicalRet
  unfold ret at canonical
  have regs := d.regs
  unfold Kept at regs
  have test : Located b t exitPath ∧
      trace t exitPath = exitPath.map (event b s q) ∧
      (∀ o ∈ exitPath.map (event b s q), permits r o) ∧
      Preserved s (roll t exitPath) ∧ (roll t exitPath).regs.rax = 0 ∧ (roll t exitPath).mem = t.mem := by
    simp [exitPath,Preserved,d.pc,d.running,d.sp,regs,frame,im,link,canonical,e.returnR,
      OnStreamClose.X86_64.zero,BitVec.sub_add_cancel,
      show s.regs.rsp - 72#64 + 80#64 = s.regs.rsp + 8#64 by bv_omega,
      show Value.trunc .d 0#64 = 0#64 by decide,event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t exitPath,?_,rest⟩
  unfold Part
  rw [← tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.YamuxStream.X86_64
