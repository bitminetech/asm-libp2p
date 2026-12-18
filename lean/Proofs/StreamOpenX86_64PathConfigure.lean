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



theorem stepConfigure (e : Boundary r b s q) (d : Live s t (b+139))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m)
    (nz : slot q ≠ 0) (h3 : t.regs.rcx = slot q) :
    ∃ v, Part r b s q configurePath t v ∧ Live s v (b+168) ∧
      v.mem = (write (write m (frame s+64) (slot q)) (ptr s+slot q+24) (3)) ∧ v.regs.rdi = ptr s ∧ v.regs.rcx = ptr s+slot q ∧ v.regs.r8 = arg s := by
  have im := loaded e (allChanges st)
  have regs := d.regs
  unfold Kept at regs
  have g1 := (e.stack 32 (by decide)).1
  have v1 := keep32 e st
  have g2 := (e.stack 40 (by decide)).1
  have v2 := keep40 e st
  have g3 := (e.stack 64 (by decide)).2
  have st1 := wrote st (p:=frame s+64) (v:=slot q) (fun _ h => .inl (by have key : frame s+64 = frame s+64+word 0 := (by unfold word; bv_omega); rw [key] at h; exact sub 0 (by decide) h))
  have im3 := loaded e (allChanges st1)
  have g4 := (slotAccess e nz 24 (by decide)).2
  have st2 := wrote st1 (p:=ptr s+slot q+24) (v:=3) (fun _ h => .inr (.inr (.inl (slotWithin (s:=s) e.valid nz 24 (by decide) h))))
  have swap := show slot q + ptr s = ptr s + slot q from BitVec.add_comm _ _
  have swap2 := show ∀ n, slot q + (ptr s + n) = ptr s + (slot q + n) from fun _ => by bv_omega
  simp [word,read,write,ptr,arg,out,BitVec.add_assoc] at g1 v1 g2 v2 g3 im3 g4 swap swap2 im h3
  let v := roll t configurePath
  have test : Located b t configurePath ∧ trace t configurePath = configurePath.map (event b s q) ∧
      (∀ o ∈ configurePath.map (event b s q), permits r o) ∧
      Live s v (b+168) ∧
      v.mem = (write (write m (frame s+64) (slot q)) (ptr s+slot q+24) (3)) ∧ v.regs.rdi = ptr s ∧ v.regs.rcx = ptr s+slot q ∧ v.regs.r8 = arg s := by
    simp [v,configurePath,d.pc,d.running,d.sp,mem,g1,v1,g2,v2,g3,im3,g4,swap,swap2,im,h3,live_iff,regs,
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
