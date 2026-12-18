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


theorem start (e : Boundary r b s q) :
    ∃ v, Part r b s q savePath s v ∧ v.rip = (b-3728) ∧ v.ms = none ∧ v.regs.rsp = link s ∧ Kept s v ∧
      v.mem = write (lookupMem s q) (link s) (b+80) ∧ ptr v = ptr s ∧ arg v = arg s ∧ out v = (frame s+64) := by
  have index := initIndex e
  have peers := initPeers e
  have he := peerEq q
  have im3 := localImage e (inputsAll s)
  have im4 := localImage e (savedAll s q)
  have im5 := loaded e (allChanges (resetOne e))
  have im6 := loaded e (allChanges (resetBoth e))
  have swap : peer q + ptr s = ptr s + peer q := BitVec.add_comm _ _
  have im1 := localImage e (low s)
  have g1 := (e.stack 32 (by decide)).2
  have g2 := (e.stack 40 (by decide)).2
  have g3 := (e.stack 48 (by decide)).2
  have g4 := e.inputR 0 (by decide)
  have g5 := (e.stateRights 1328 (by have := peerRange e.valid; omega)).1
  have g6 := (peerAccess e 168 (by decide)).2
  have g7 := (peerAccess e 176 (by decide)).2
  have g8 := e.linkW
  have ca := e.cLookup
  simp only [BitVec.sub_eq_add_neg] at ca
  have swap2 : ∀ n, peer q + (ptr s + n) = ptr s + (peer q + n) := fun _ => by bv_omega
  simp [frame,word,read,write,ptr,arg,out,link,BitVec.add_assoc,lookupMem,reset,saved,inputs] at im1 g1 g2 g3 g4 g5 g6 g7 g8 ca swap2 im3 im4 im5 im6 swap index peers he
  let v := roll s savePath
  have test : Located b s savePath ∧ trace s savePath = savePath.map (event b s q) ∧
      (∀ o ∈ savePath.map (event b s q), permits r o) ∧
      v.rip = (b-3728) ∧ v.ms = none ∧ v.regs.rsp = link s ∧ Kept s v ∧ v.mem = write (lookupMem s q) (link s) (b+80) ∧ ptr v = ptr s ∧ arg v = arg s ∧ out v = (frame s+64) := by
    simp [show b-3728#64 = b+18446744073709547888#64 by bv_omega,v,frame,savePath,lookupMem,reset,saved,inputs,im1,g1,g2,g3,g4,g5,g6,g7,g8,ca,swap2,im3,im4,im5,im6,swap,index,peers,he,ShellSize.X86_64.imul_low,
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
