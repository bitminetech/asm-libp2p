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



theorem stepSuccessor (e : Boundary r b s q) (d : Live s t (b+494))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m)
    (loc0 : Stable (localBytes s) n m) (z : Word) (h0 : t.regs.rdi = ptr s) (h5 : t.regs.r9 = z) :
    ∃ v, Part r b s q successorPath t v ∧ Live s v (b+519) ∧
      v.mem = m ∧ v.regs.rdi = ptr s ∧ v.regs.r11 = read n (ptr s+1312) + z * 368 + 120 := by
  have im := loaded e (allChanges st)
  have regs := d.regs
  unfold Kept at regs
  have g1 := (e.stateRights 1312 (by have := connRange e.valid; omega)).1
  have val := loc0.read (p:=ptr s+1312) (fun _ h g => (e.stackApart _ (.inl g)) (sub 1312 (by have := connRange e.valid; omega) h))
  simp [word,read,write,ptr,arg,out,BitVec.add_assoc] at g1 val im h0 h5
  let v := roll t successorPath
  have test : Located b t successorPath ∧ trace t successorPath = successorPath.map (event b s q) ∧
      (∀ o ∈ successorPath.map (event b s q), permits r o) ∧
      Live s v (b+519) ∧
      v.mem = m ∧ v.regs.rdi = ptr s ∧ v.regs.r11 = read n (ptr s+1312) + z * 368 + 120 := by
    simp [v,successorPath,d.pc,d.running,d.sp,mem,g1,val,im,h0,h5,live_iff,regs,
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
