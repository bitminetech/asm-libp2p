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



theorem stepMux (e : Boundary r b s q) (d : Live s t (b+53))
    (mem : t.mem = (initial s q)) (st : Stable (Rest s q) (saved s) (initial s q))
    (nq : ¬quic q) (h0 : t.regs.rdi = ptr s) (h3 : t.regs.rcx = ptr s+conn q) (h4 : t.regs.r8 = q.flags) :
    ∃ v, Part r b s q muxPath t v ∧ Live s v (if yamux q then (b+76) else (b+83)) ∧
      v.mem = (initial s q) ∧ v.regs.rdi = ptr s ∧ v.regs.rcx = ptr s+conn q ∧ v.regs.r9 = q.nextId ∧ v.regs.r10 = 1 := by
  have im := loaded e (allChanges st)
  have regs := d.regs
  unfold Kept at regs
  have val := initId e nq
  have gr := (connAccess e 1488 (by decide)).1
  have ca : canonical (b+83#64) = true := e.branches 83 (by decide)
  simp [word,read,write,ptr,arg,out,BitVec.add_assoc] at val gr ca im h0 h3 h4
  let v := roll t muxPath
  have test : Located b t muxPath ∧ trace t muxPath = muxPath.map (event b s q) ∧
      (∀ o ∈ muxPath.map (event b s q), permits r o) ∧
      Live s v (if yamux q then (b+76) else (b+83)) ∧
      v.mem = (initial s q) ∧ v.regs.rdi = ptr s ∧ v.regs.rcx = ptr s+conn q ∧ v.regs.r9 = q.nextId ∧ v.regs.r10 = 1 := by
    by_cases hz : q.flags &&& 2#64 = 0#64 <;> simp [v,muxPath,d.pc,d.running,d.sp,mem,val,gr,ca,im,h0,h3,h4,live_iff,regs,hz,yamux,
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
