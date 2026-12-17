import Proofs.HeapAllocX86_64Start
import Proofs.OnAcceptedX86_64Action
namespace Libp2p.OnAccepted.X86_64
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




theorem freeCall (e : Boundary r b s q) (d : Live s t (b+271)) (mem : t.mem = configured b s q)
    (h : Stable (Rest s q) (ins s) (configured b s q)) (state : ptr t = ptr s) :
    ∃ u, Part r b s q (undoPath) t u ∧ u.rip = b-62400 ∧ u.ms = none ∧ u.regs.rsp = link s ∧ Kept s u ∧ u.mem = write (configured b s q) (link s) (b+281) ∧ ptr u = ptr s ∧ arg u = frame s+48 := by
  have regs := d.regs
  unfold Kept at regs
  have im := loaded e (allChanges h)
  have ca : canonical (b+18446744073709489216#64) = true := by rw [show b+18446744073709489216#64 = b-62400 by bv_omega]; exact e.cFree
  have lw := e.linkW

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im state ca lw
  let path := undoPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      (roll t path).rip = b-62400 ∧ (roll t path).ms = none ∧ (roll t path).regs.rsp = link s ∧ Kept s (roll t path) ∧ (roll t path).mem = write (configured b s q) (link s) (b+281) ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = frame s+48 := by
    simp [path,undoPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,state,ca,lw,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
    all_goals bv_omega
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (undoPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.OnAccepted.X86_64
