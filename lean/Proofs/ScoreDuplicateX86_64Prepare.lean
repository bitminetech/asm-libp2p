import Proofs.ScoreDuplicateX86_64Writes
import Proofs.ScoreDuplicateX86_64Window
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


theorem prepareArgs (e : Boundary r b s q) (d : Live s t (b+98)) (mem : t.mem = saved s) (r0 : ptr t = ptr s) (r5 : t.regs.r8 = word q.peer) (r8 : t.regs.r9 = word q.topic) :
    ∃ u, Part r b s q (preparePath) t u ∧ Live s u (b+122) ∧ u.mem = prepared s q 0 ∧ ptr u = ptr s ∧ arg u = frame s+24 := by
  have regs := d.regs
  unfold Kept at regs
  have im := localImage e (savedAll s)
  have im1 := loaded e (allChanges (restStack (indexedSafe s q) q))
  have w1 := (e.stack 24 (by decide)).2
  have im2 := loaded e (allChanges (restStack (locationSafe s q) q))
  have w2 := (e.stack 32 (by decide)).2
  have im3 := loaded e (allChanges (restStack (preparedSafe s q 0) q))
  have w3 := (e.stack 40 (by decide)).2

  simp [prepared,located,indexed,word,read,write,ptr,arg,out,link,BitVec.add_assoc] at r0 r5 r8 im im1 im2 im3 w1 w2 w3
  let path := preparePath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+122) ∧ (roll t path).mem = prepared s q 0 ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = frame s+24 := by
    simp [path,preparePath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      r0,r5,r8,im,im1,im2,im3,w1,w2,w3,prepared,located,indexed,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (preparePath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem penaltyArgs (e : Boundary r b s q) (d : Live s t (b+129)) (mem : t.mem = saved s) (r0 : ptr t = ptr s) (r5 : t.regs.r8 = word q.peer) (r8 : t.regs.r9 = word q.topic) :
    ∃ u, Part r b s q (penaltyPath) t u ∧ Live s u (b+153) ∧ u.mem = prepared s q 1 ∧ ptr u = ptr s ∧ arg u = frame s+24 := by
  have regs := d.regs
  unfold Kept at regs
  have im := localImage e (savedAll s)
  have im1 := loaded e (allChanges (restStack (indexedSafe s q) q))
  have w1 := (e.stack 24 (by decide)).2
  have im2 := loaded e (allChanges (restStack (locationSafe s q) q))
  have w2 := (e.stack 32 (by decide)).2
  have im3 := loaded e (allChanges (restStack (preparedSafe s q 1) q))
  have w3 := (e.stack 40 (by decide)).2

  simp [prepared,located,indexed,word,read,write,ptr,arg,out,link,BitVec.add_assoc] at r0 r5 r8 im im1 im2 im3 w1 w2 w3
  let path := penaltyPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+153) ∧ (roll t path).mem = prepared s q 1 ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = frame s+24 := by
    simp [path,penaltyPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      r0,r5,r8,im,im1,im2,im3,w1,w2,w3,prepared,located,indexed,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (penaltyPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.ScoreDuplicate.X86_64
