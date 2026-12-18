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



theorem stepPublish (e : Boundary r b s q) (d : Live s t (b+292))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s q) m)
    (val : read m (frame s+112) = indexOf q)  :
    ∃ v, Part r b s q publishPath t v ∧ Live s v (b+314) ∧
      v.mem = (write m (ptr s+peer q+80) (indexOf q)) := by
  have im := loaded e (allChanges st)
  have regs := d.regs
  unfold Kept at regs
  have g1 := (e.stack 32 (by decide)).1
  have v1 := keep32 e st
  have g2 := (e.stack 48 (by decide)).1
  have v2 := keep48 e st
  have swap := show peer q + ptr s = ptr s + peer q from BitVec.add_comm _ _
  have swap2 := show ∀ k, peer q + (ptr s + k) = ptr s + (peer q + k) from fun _ => by bv_omega
  have g3 := (e.stack 112 (by decide)).1
  have g4 := (peerAccess e 80 (by decide)).2
  have st1 := wrote st (p:=ptr s+peer q+80) (v:=indexOf q) (fun _ h => .inr (.inr (.inl (peerWithin (s:=s) e.valid 80 (by decide) h))))
  simp [word,read,write,ptr,arg,out,BitVec.add_assoc] at g1 v1 g2 v2 swap swap2 g3 val g4 im
  let v := roll t publishPath
  have test : Located b t publishPath ∧ trace t publishPath = publishPath.map (event b s q) ∧
      (∀ o ∈ publishPath.map (event b s q), permits r o) ∧
      Live s v (b+314) ∧
      v.mem = (write m (ptr s+peer q+80) (indexOf q)) := by
    simp [v,publishPath,d.pc,d.running,d.sp,mem,g1,v1,g2,v2,swap,swap2,g3,val,g4,im,live_iff,regs,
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
