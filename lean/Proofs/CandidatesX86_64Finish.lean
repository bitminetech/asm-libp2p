import Proofs.CandidatesX86_64Compare
namespace Libp2p.Candidates.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request} {m n : Mem}

variable {xs : List Index} {i j : Nat}

theorem finishRun (e : Boundary r b s q)
    (h : Frame b s t q m 383 i j) (z : Data s q xs m)
    : ∃ u, Segment r b t (phase b s q i j finishPath) u ∧ u.regs.rax = 0 ∧ u.mem = m.writeSize .q (arg s) (word j) ∧ Preserved s u := by
  apply runPhase e (xs:=finishPath)
  obtain ⟨pc,live,stack,ptrEq,argEq,pEq,cEq,idx,outCount,mem,kept⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have imageNow : ImageLoaded b m := loaded e z.full
  have stable := z.full.word (p:=arg s) (v:=word j) (fun _ h => Or.inr h)
  have after := loaded e stable
  have wr := e.countW
  have ra := stable.read (p:=s.regs.rsp) (fun _ hp ho => (e.separate _ ho).2 hp)
  have rr := e.retR
  have cr := e.canonicalRet
  simp [arg,ret] at wr ra after cr
  simp [ptr,arg,peers,column,read,BitVec.add_assoc] at pc live stack ptrEq argEq pEq cEq idx outCount mem
  simp [Frame,Kept,Preserved,trace,Located,roll,phase,mark,ptr,arg,peers,column,
      effect,load,store,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,restart,
      OnStreamClose.X86_64.eqFlag,below,ShellSize.X86_64.trunc_quad,aboveEq,
      Slot.X86_64.trunc_double,Slot.low32,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      finishPath,wr,after,ra,rr,cr,pc,live,stack,ptrEq,argEq,pEq,cEq,idx,outCount,mem,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,imageNow]

end Libp2p.Candidates.X86_64
