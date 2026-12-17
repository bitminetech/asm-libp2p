import Proofs.SortScoreX86_64Scaled
namespace Libp2p.SortScore.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request} {m n : Mem}

variable {xs : List Peer} {i j : Nat} {x y : Peer}

theorem doneRun (e : Boundary r b s q)
    (h : AtPhase b s t q m (.outer i)) (z : Data s q xs m)
    (endList : ¬word i < word q.input.length)
    : ∃ u, Segment r b t (phase b s 0 0 donePath) u ∧ u.regs.rax = 0 ∧ u.mem = m ∧ Preserved s u := by
  apply runPhase e (xs:=donePath)
  obtain ⟨pc,live,stack,ptrEq,tblEq,count,idx,mem,kept⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have imageNow : ImageLoaded b m := loaded e z.safe
  have ok274 : canonical (b+274#64) = true := e.targets 274 (by decide)
  have ra : m.readSize .q s.regs.rsp = ret s :=
    z.safe.read (fun p hp ho => (e.separate _ ho).2 hp)
  have rr := e.retR
  have cr := e.canonicalRet
  unfold ret at ra cr
  simp [ptr,arg,table,read,BitVec.add_assoc] at pc live stack ptrEq tblEq count idx mem
  simp [BitVec.lt_def,word] at endList
  simp [Frame,AtPhase,AtNew,AtOld,AtCmp,Carry,Kept,Preserved,trace,Located,roll,phase,mark,ptr,arg,table,
      effect,load,store,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,previous,back,restart,
      OnStreamClose.X86_64.eqFlag,below,ShellSize.X86_64.trunc_quad,aboveEq,
      ShellSize.X86_64.multiplied,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      donePath,scaled,inc,narrow,scoreAt,endList,ra,rr,cr,ok274,pc,live,stack,ptrEq,tblEq,count,idx,mem,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,imageNow]

end Libp2p.SortScore.X86_64
