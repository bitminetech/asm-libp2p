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


theorem start (e : Boundary r b s q) :
    ∃ v, Part r b s q savePath s v ∧ Live s v (if quic q then (b+93) else (b+53)) ∧
      v.mem = initial s q ∧ ptr v = ptr s ∧ v.regs.rcx = ptr s+conn q ∧ v.regs.r8 = q.flags ∧ v.regs.r9 = 0 := by
  have g := headerRead e (self _ _) 0 (by decide)
  simp [word] at g
  have connLoad := g.trans e.fields.connection
  have flags := initFlags e
  have im3 := localImage e (inputsAll s)
  have im4 := localImage e (savedAll s)
  have im5 := localImage e (initLocal s q)
  have swap : conn q + ptr s = ptr s + conn q := BitVec.add_comm _ _
  have im1 := localImage e (low s)
  have g1 := (e.stack 32 (by decide)).2
  have g2 := (e.stack 40 (by decide)).2
  have g3 := (e.stack 48 (by decide)).2
  have g4 := e.inputR 0 (by decide)
  have g5 := (e.stack 64 (by decide)).2
  have g7 := (connAccess e 8 (by decide)).1
  have swap2 : ∀ n, conn q + (ptr s + n) = ptr s + (conn q + n) := fun _ => by bv_omega
  have ca : canonical (b+93#64) = true := e.branches 93 (by decide)
  simp [frame,word,read,write,ptr,arg,out,link,BitVec.add_assoc,initial,saved,inputs] at im1 g1 g2 g3 g4 g5 g7 swap2 ca im3 im4 im5 swap connLoad flags
  let v := roll s savePath
  have test : Located b s savePath ∧ trace s savePath = savePath.map (event b s q) ∧
      (∀ o ∈ savePath.map (event b s q), permits r o) ∧
      Live s v (if quic q then (b+93) else (b+53)) ∧
      v.mem = initial s q ∧ ptr v = ptr s ∧ v.regs.rcx = ptr s+conn q ∧ v.regs.r8 = q.flags ∧ v.regs.r9 = 0 := by
    by_cases hz : q.flags &&& 1024#64 = 0#64 <;> simp [v,frame,savePath,initial,saved,inputs,im1,g1,g2,g3,g4,g5,g7,swap2,ca,im3,im4,im5,swap,connLoad,flags,live_iff,hz,quic,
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
