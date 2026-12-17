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

theorem priorRun (e : Boundary r b s q)
    (h : AtPhase b s t q m (.inner i (j+1) x)) (z : Data s q xs m)
    (fit : j+1 < q.input.length) (found : xs[j]? = some y)
    (member : y ∈ q.input)
    : ∃ u, Segment r b t (phase b s j y priorPath) u ∧ AtOld b s u q m i j x (q.score y) := by
  apply runPhase e (xs:=priorPath)
  obtain ⟨⟨pc,live,stack,ptrEq,tblEq,count,idx,mem,kept⟩,⟨inner,saved,held⟩⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have imageNow : ImageLoaded b m := loaded e z.safe
  have ok261 : canonical (b+261#64) = true := e.targets 261 (by decide)
  have rd := z.contents _ _ found
  have grant := e.listR j (by omega)
  have score := Data.score e z member
  have sc := e.scoreR y member
  simp [ptr,table,read] at rd grant score sc
  have nz := nonzero j (Nat.le_trans (Nat.le_of_lt fit) e.valid.capacity)
  simp [ptr,arg,table,read,BitVec.add_assoc] at pc live stack ptrEq tblEq count idx mem  inner saved held
  simp [Frame,AtPhase,AtNew,AtOld,AtCmp,Carry,Kept,Preserved,trace,Located,roll,phase,mark,ptr,arg,table,
      effect,load,store,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,previous,back,restart,
      OnStreamClose.X86_64.eqFlag,below,ShellSize.X86_64.trunc_quad,aboveEq,
      ShellSize.X86_64.multiplied,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      priorPath,scaled,inc,narrow,scoreAt,rd,grant,score,sc,nz,prevCell,priorIndex,priorIndex,ok261,pc,live,stack,ptrEq,tblEq,count,idx,mem,inner,saved,held,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,imageNow]

end Libp2p.SortScore.X86_64
