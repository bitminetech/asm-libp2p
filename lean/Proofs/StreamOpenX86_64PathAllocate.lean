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



theorem stepAllocate (e : Boundary r b s q) (d : Live s t (b+93))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m)
     (h0 : t.regs.rdi = ptr s) (h5 : t.regs.r9 = wire q) :
    ∃ v, Part r b s q allocatePath t v ∧
      v.rip = (b-77872) ∧ v.ms = none ∧ v.regs.rsp = link s ∧ Kept s v ∧ v.mem = (write (write (write m (frame s+72) (wire q)) (frame s+80) (1)) (link s) (b+125)) ∧ v.regs.rdi = ptr s ∧ v.regs.rsi = (frame s+64) ∧ v.regs.rdx = (frame s+88) := by
  have im := loaded e (allChanges st)
  have regs := d.regs
  unfold Kept at regs
  have callpc := e.cAlloc
  have linkW := e.linkW
  have g1 := (e.stack 72 (by decide)).2
  have st1 := wrote st (p:=frame s+72) (v:=wire q) (fun _ h => .inl (by have key : frame s+72 = frame s+64+word 8 := (by unfold word; bv_omega); rw [key] at h; exact sub 8 (by decide) h))
  have im1 := loaded e (allChanges st1)
  have g2 := (e.stack 80 (by decide)).2
  have st2 := wrote st1 (p:=frame s+80) (v:=1) (fun _ h => .inl (by have key : frame s+80 = frame s+64+word 16 := (by unfold word; bv_omega); rw [key] at h; exact sub 16 (by decide) h))
  have im2 := loaded e (allChanges st2)
  simp [word,read,write,ptr,arg,out,BitVec.add_assoc,link,BitVec.sub_eq_add_neg] at g1 im1 g2 im2 callpc linkW im h0 h5
  let v := roll t allocatePath
  have test : Located b t allocatePath ∧ trace t allocatePath = allocatePath.map (event b s q) ∧
      (∀ o ∈ allocatePath.map (event b s q), permits r o) ∧
      v.rip = (b-77872) ∧ v.ms = none ∧ v.regs.rsp = link s ∧ Kept s v ∧ v.mem = (write (write (write m (frame s+72) (wire q)) (frame s+80) (1)) (link s) (b+125)) ∧ v.regs.rdi = ptr s ∧ v.regs.rsi = (frame s+64) ∧ v.regs.rdx = (frame s+88) := by
    simp [v,allocatePath,d.pc,d.running,d.sp,mem,g1,im1,g2,im2,callpc,linkW,im,h0,h5,live_iff,regs,BitVec.sub_eq_add_neg,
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
