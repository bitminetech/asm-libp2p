import Proofs.OnPartialSendX86_64Read
namespace Libp2p.OnPartialSend.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


theorem chooseFull (e : Boundary r b s q) (d : Live s t (b+205)) (mem : t.mem = ready b s q) :
    ∃ u, Part r b s q (fullPath) t u ∧ Live s u (b+241) ∧ u.mem = ready b s q ∧ arg u = arg s + 448 := by
  have regs := d.regs
  unfold Kept at regs
  have st := restStack (readySafe b s q) q
  have im := loaded e (allChanges st)
  have g8 := (e.stack 8 (by decide)).1
  have input := keep8 e st
  have ca : canonical (b+241#64) = true := e.cSend
  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im input g8 ca
  let path := fullPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+241) ∧ (roll t path).mem = ready b s q ∧ arg (roll t path) = arg s + 448 := by
    simp [path,fullPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,input,g8,ca,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.neFlag]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (fullPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem inspectMeta (e : Boundary r b s q) (d : Live s t (b+219)) (mem : t.mem = ready b s q) :
    ∃ u, Part r b s q (metadataPath) t u ∧ Live s u (if metaLen q = 0 then b+264 else b+234) ∧ u.mem = ready b s q ∧ arg u = arg s := by
  have regs := d.regs
  unfold Kept at regs
  have st := restStack (readySafe b s q) q
  have im := loaded e (allChanges st)
  have g8 := (e.stack 8 (by decide)).1
  have input := keep8 e st
  have gt := (e.metaR)
  have v := metadataValue e (scratchWrites (readySafe b s q))
  have ca : canonical (b+264#64) = true := e.cQuit
  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im input g8 gt v ca
  let path := metadataPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if metaLen q = 0 then b+264 else b+234) ∧ (roll t path).mem = ready b s q ∧ arg (roll t path) = arg s := by
    by_cases hz : metaLen q = 0#64 <;> simp [path,metadataPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,input,g8,gt,v,ca,hz,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.neFlag]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (metadataPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem chooseMeta (e : Boundary r b s q) (d : Live s t (b+234)) (mem : t.mem = ready b s q) (same : arg t = arg s) :
    ∃ u, Part r b s q (shortPath) t u ∧ Live s u (b+241) ∧ u.mem = ready b s q ∧ arg u = arg s + 296 := by
  have regs := d.regs
  unfold Kept at regs
  have st := restStack (readySafe b s q) q
  have im := loaded e (allChanges st)

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im same
  let path := shortPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+241) ∧ (roll t path).mem = ready b s q ∧ arg (roll t path) = arg s + 296 := by
    simp [path,shortPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,same,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.neFlag]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (shortPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.OnPartialSend.X86_64
