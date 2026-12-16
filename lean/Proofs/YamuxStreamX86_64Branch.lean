import Proofs.YamuxStreamX86_64Reads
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

theorem stepBranch (e : Boundary r b s q) (d : Live s t (b+69)) (mem : t.mem = found b s q) :
    ∃ u, Part r b s q (branchPath) t u ∧ Live s u (if q.side = 0 then b+124 else b+87) ∧ u.mem = found b s q ∧ out u = out s ∧ u.regs.rax = lookup q q.side := by
  have regs := d.regs
  unfold Kept at regs
  have st := foundRest b s q
  have im := loaded e (allChanges st)
  have g16 := (e.stack 16 (by decide)).1
  have g40 := (e.stack 40 (by decide)).1
  have outAddr := keep16 e st
  have side := sideFound e
  have value := valueFound b s q
  have gr := e.resultRights.1
  have canon : canonical (b+124#64) = true := e.c124

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im g16 g40 outAddr side value gr
  let path := branchPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if q.side = 0 then b+124 else b+87) ∧ (roll t path).mem = found b s q ∧ out (roll t path) = out s ∧ (roll t path).regs.rax = lookup q q.side := by
    by_cases hz : q.side = 0#64 <;> simp [path,branchPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,g16,g40,outAddr,side,value,gr,canon,hz,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (branchPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem stepCheck (e : Boundary r b s q) (d : Live s t (b+87)) (mem : t.mem = found b s q) (argOut : out t = out s) (val : t.regs.rax = lookup q q.side) :
    ∃ u, Part r b s q (checkPath) t u ∧ Live s u (if lookup q q.side = 0 then b+96 else b+284) ∧ u.mem = found b s q ∧ out u = out s := by
  have regs := d.regs
  unfold Kept at regs
  have st := foundRest b s q
  have im := loaded e (allChanges st)
  have canon : canonical (b+284#64) = true := e.c284

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im argOut val
  let path := checkPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if lookup q q.side = 0 then b+96 else b+284) ∧ (roll t path).mem = found b s q ∧ out (roll t path) = out s := by
    by_cases hz : lookup q q.side = 0#64 <;> simp [path,checkPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,argOut,val,canon,hz,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (checkPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem stepDuplicate (e : Boundary r b s q) (d : Live s t (b+124)) (mem : t.mem = found b s q) (argOut : out t = out s) (val : t.regs.rax = lookup q q.side) :
    ∃ u, Part r b s q (duplicatePath) t u ∧ Live s u (if lookup q q.side = 0 then b+133 else b+277) ∧ u.mem = found b s q ∧ out u = out s := by
  have regs := d.regs
  unfold Kept at regs
  have st := foundRest b s q
  have im := loaded e (allChanges st)
  have canon : canonical (b+277#64) = true := e.c277

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im argOut val
  let path := duplicatePath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if lookup q q.side = 0 then b+133 else b+277) ∧ (roll t path).mem = found b s q ∧ out (roll t path) = out s := by
    by_cases hz : lookup q q.side = 0#64 <;> simp [path,duplicatePath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,argOut,val,canon,hz,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (duplicatePath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem stepParity (e : Boundary r b s q) (d : Live s t (b+133)) (mem : t.mem = found b s q) (argOut : out t = out s) :
    ∃ u, Part r b s q (parityPath) t u ∧ Live s u (if (q.flags ^^^ q.stream.wire) &&& 1#64 = 0 then b+277 else b+155) ∧ u.mem = found b s q ∧ out u = out s ∧ u.regs.rcx = ptr s+conn q := by
  have regs := d.regs
  unfold Kept at regs
  have st := foundRest b s q
  have im := loaded e (allChanges st)
  have g48 := (e.stack 48 (by decide)).1
  have g32 := (e.stack 32 (by decide)).1
  obtain ⟨_,hi⟩ := ownerRange e.valid
  have eq : ptr s+word ((conn q).toNat+8) = ptr s+conn q+8 := by
    simp [word,BitVec.ofNat_add,BitVec.add_assoc]
  have rights := (e.stateRights ((conn q).toNat+8) (fixed e.valid (by omega))).1
  rw [eq] at rights
  have gr := rights
  have value := (stateFound e 8 (by decide)).trans e.fields.flags
  have id := wireFound e
  have co := connFound e
  have canon : canonical (b+277#64) = true := e.c277

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im argOut g48 g32 gr value id co
  let path := parityPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if (q.flags ^^^ q.stream.wire) &&& 1#64 = 0 then b+277 else b+155) ∧ (roll t path).mem = found b s q ∧ out (roll t path) = out s ∧ (roll t path).regs.rcx = ptr s+conn q := by
    by_cases hz : (q.flags ^^^ q.stream.wire) &&& 1#64 = 0#64 <;> simp [path,parityPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,argOut,g48,g32,gr,value,id,co,canon,hz,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (parityPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem stepBacklog (e : Boundary r b s q) (d : Live s t (b+155)) (mem : t.mem = found b s q) (argOut : out t = out s) (co : t.regs.rcx = ptr s+conn q) :
    ∃ u, Part r b s q (backlogPath) t u ∧ Live s u (if 256 ≤ q.backlog.toNat then b+253 else b+170) ∧ u.mem = found b s q ∧ out u = out s ∧ u.regs.rax = q.backlog := by
  have regs := d.regs
  unfold Kept at regs
  have st := foundRest b s q
  have im := loaded e (allChanges st)
  obtain ⟨_,hi⟩ := ownerRange e.valid
  have eq : ptr s+word ((conn q).toNat+1536) = ptr s+conn q+1536 := by
    simp [word,BitVec.ofNat_add,BitVec.add_assoc]
  have rights := (e.stateRights ((conn q).toNat+1536) (fixed e.valid (by omega))).1
  rw [eq] at rights
  have gr := rights
  have value := (stateFound e 1536 (by decide)).trans e.fields.backlog
  have canon : canonical (b+253#64) = true := e.c253

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im argOut co gr value
  let path := backlogPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if 256 ≤ q.backlog.toNat then b+253 else b+170) ∧ (roll t path).mem = found b s q ∧ out (roll t path) = out s ∧ (roll t path).regs.rax = q.backlog := by
    by_cases hz : 256 ≤ q.backlog.toNat <;> simp [path,backlogPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,argOut,co,gr,value,HeapAlloc.X86_64.geFlag,canon,hz,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (backlogPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.YamuxStream.X86_64
