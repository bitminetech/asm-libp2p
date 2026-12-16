import Requirements.StreamProposeX86_64Equal
import Proofs.StreamProposeX86_64Start
namespace Libp2p.StreamPropose.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}
open StreamQueue (Bytes Clear)
open StreamQueue.X86_64 (self weaken keep wordStable byteStable)

theorem appFirst (e : Boundary r b s q) (side : q.proposals ≠ 0) :
    ∃ t, Segment r b s (appTrace b s q) t ∧ Fixed s t ∧ AppArgs b s t q := by
  let xs : List (Fin 26) := [0, 1, 2, 3, 4, 5, 6, 7, 18, 19, 20, 21, 22, 23]
  have im := loaded e (widenLocal (oneStable s))
  have pa := pairStable s q
  have im1 := loaded e (widenLocal pa)
  have im2 := loaded e (widenLocal (appStable s q))
  have val := e.data.1
  have val1 := listValue e
  have val2 := indexValue e _ pa
  have ready := (BitVec.add_comm (word q.proposals) (word q.index*136)).trans (indexWord q)
  have nz : word q.proposals ≠ 0 := nonzero e.valid side
  have free := e.appPC
  have dest := e.branchPC
  simp [slot,frame,ptr,arg,src,appState,application,pair,spill,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] at im im1 im2 val val1 nz val2 ready free dest
  have commute (n : Word) : word q.stream + (s.regs.rdi + n) = s.regs.rdi + (word q.stream + n) := by rw [←BitVec.add_assoc,BitVec.add_comm (word q.stream),BitVec.add_assoc]
  unfold word at commute
  have check : Located b s xs ∧ trace s xs = appTrace b s q ∧
      Fixed s (roll s xs) ∧ AppArgs b s (roll s xs) q := by
    simp [commute,AppArgs,Fixed,Kept,xs,roll,trace,Located,effect,load,store,callEffect,plus,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      branch,Cc.eval,Flags.fromResult,Flags.logic,ShellSize.X86_64.multiplied,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      ShellSize.X86_64.trunc_quad,appTrace,ptr,arg,src,appState,application,pair,slot,frame,spill,ret,readStored,word,
      e.codeImage,e.entry,e.live,free,dest,val,val1,nz,im,im1,im2,val2,ready]
  obtain ⟨loc,tr,out⟩ := check
  have grant : ∀ o ∈ trace s xs, permits r o := by
    rw [tr]
    have w0 := (e.stack 0 (by decide)).2
    have w1 := (e.stack 5 (by decide)).2
    have w2 := (e.stack 6 (by decide)).2
    have w3 := (e.stack 7 (by decide)).2
    have w4 := (e.stack 8 (by decide)).2
    simp [slot,frame,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] at w0 w1 w2 w3 w4
    simp [appTrace,permits,slot,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,e.requestR,e.listR,e.indexR,w0,w1,w2,w3,w4]
    simpa only [BitVec.add_assoc] using And.intro e.listR e.indexR
  exact ⟨_,tr ▸ loc.run e.code grant,out⟩

end Libp2p.StreamPropose.X86_64
