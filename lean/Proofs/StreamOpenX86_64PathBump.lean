import Proofs.HeapAllocX86_64Memory
import Proofs.StreamOpenX86_64Ranges
namespace Libp2p.StreamOpen.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)



theorem stepBump (e : Boundary r b s q) (d : Live s t (b+83))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m)
     (h0 : t.regs.rdi = ptr s) (h3 : t.regs.rcx = ptr s+conn q) (h5 : t.regs.r9 = q.nextId) (h6 : t.regs.r10 = (if yamux q then 2 else 1)) :
    ∃ v, Part r b s q bumpPath t v ∧ Live s v (b+93) ∧
      v.mem = write m (ptr s+conn q+1488) (following q) ∧ v.regs.rdi = ptr s ∧ v.regs.r9 = q.nextId := by
  have im := loaded e (allChanges st)
  have regs := d.regs
  unfold Kept at regs
  have gr := (connAccess e 1488 (by decide)).2
  have swap : (if yamux q then (2:Word) else 1) + q.nextId = following q := BitVec.add_comm _ _
  simp [word,read,write,ptr,arg,out,BitVec.add_assoc] at gr swap im h0 h3 h5 h6
  let v := roll t bumpPath
  have test : Located b t bumpPath ∧ trace t bumpPath = bumpPath.map (event b s q) ∧
      (∀ o ∈ bumpPath.map (event b s q), permits r o) ∧
      Live s v (b+93) ∧
      v.mem = write m (ptr s+conn q+1488) (following q) ∧ v.regs.rdi = ptr s ∧ v.regs.r9 = q.nextId := by
    simp [v,bumpPath,d.pc,d.running,d.sp,mem,gr,swap,im,h0,h3,h5,h6,live_iff,regs,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.neFlag]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨v,?_,rest⟩
  unfold Part
  rw [← tr]
  exact loc.run e.code (tr.symm ▸ ok)

end Libp2p.StreamOpen.X86_64
