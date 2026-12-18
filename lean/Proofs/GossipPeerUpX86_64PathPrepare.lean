import Proofs.HeapAllocX86_64Memory
import Proofs.GossipPeerUpX86_64Ranges
namespace Libp2p.GossipPeerUp.X86_64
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



theorem stepPrepare (e : Boundary r b s q) (d : Live s t (b+80))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s q) m)
    (width : read m (ptr s+1176) = word q.width)
    (offset : read (write (write (write m (frame s+72) (word (bytes q))) (frame s+80) (0)) (frame s+88) (word (bytes q))) (frame s+64) = ring q)  :
    ∃ v, Part r b s q preparePath t v ∧
      v.rip = (b-56992) ∧ v.ms = none ∧ v.regs.rsp = link s ∧ Kept s v ∧ v.mem = (write (write (write (write m (frame s+72) (word (bytes q))) (frame s+80) (0)) (frame s+88) (word (bytes q))) (link s) (b+143)) ∧ v.regs.rdi = (frame s+72) ∧ v.regs.rsi = (ptr s+ring q) := by
  have im := loaded e (allChanges st)
  have regs := d.regs
  unfold Kept at regs
  have callpc := e.cWipe
  have linkW := e.linkW
  have g1 := (e.stack 32 (by decide)).1
  have v1 := keep32 e st
  have g2 := (e.stateRights 1176 (by have := peerRange e.valid; omega)).1
  have be := bytesEq q
  have g3 := (e.stack 72 (by decide)).2
  have st1 := wrote st (p:=frame s+72) (v:=word (bytes q)) (fun _ h => .inl (by have key : frame s+72 = frame s+64+word 8 := (by unfold word; bv_omega); rw [key] at h; exact sub 8 (by decide) h))
  have im3 := loaded e (allChanges st1)
  have g4 := (e.stack 80 (by decide)).2
  have st2 := wrote st1 (p:=frame s+80) (v:=0) (fun _ h => .inl (by have key : frame s+80 = frame s+64+word 16 := (by unfold word; bv_omega); rw [key] at h; exact sub 16 (by decide) h))
  have im4 := loaded e (allChanges st2)
  have g5 := (e.stack 88 (by decide)).2
  have st3 := wrote st2 (p:=frame s+88) (v:=word (bytes q)) (fun _ h => .inl (by have key : frame s+88 = frame s+64+word 24 := (by unfold word; bv_omega); rw [key] at h; exact sub 24 (by decide) h))
  have im5 := loaded e (allChanges st3)
  have g6 := (e.stack 64 (by decide)).1
  simp [word,read,write,ptr,arg,out,BitVec.add_assoc,link,BitVec.sub_eq_add_neg] at g1 v1 g2 be g3 im3 g4 im4 g5 im5 g6 width offset callpc linkW im
  let v := roll t preparePath
  have test : Located b t preparePath ∧ trace t preparePath = preparePath.map (event b s q) ∧
      (∀ o ∈ preparePath.map (event b s q), permits r o) ∧
      v.rip = (b-56992) ∧ v.ms = none ∧ v.regs.rsp = link s ∧ Kept s v ∧ v.mem = (write (write (write (write m (frame s+72) (word (bytes q))) (frame s+80) (0)) (frame s+88) (word (bytes q))) (link s) (b+143)) ∧ v.regs.rdi = (frame s+72) ∧ v.regs.rsi = (ptr s+ring q) := by
    simp [v,preparePath,d.pc,d.running,d.sp,mem,g1,v1,g2,be,g3,im3,g4,im4,g5,im5,g6,width,offset,callpc,linkW,im,live_iff,regs,BitVec.sub_eq_add_neg,ShellSize.X86_64.imul_low,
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

end Libp2p.GossipPeerUp.X86_64
