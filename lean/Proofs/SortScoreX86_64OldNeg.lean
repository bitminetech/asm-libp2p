import Proofs.SortScoreX86_64Flow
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

theorem oldNegRun (e : Boundary r b s q)
    (h : AtOld b s t q m i j x (q.score y)) (z : Data s q xs m)
    (sign : ¬(q.score y < 0x8000000000000000)) (limit : ¬(0xfff0000000000000 < q.score y))
    : ∃ u, Segment r b t (phase b s j y oldNegPath) u ∧ AtCmp b s u q m i j x (key 0 (q.score y)) := by
  apply runPhase e (xs:=oldNegPath)
  obtain ⟨⟨pc,live,stack,ptrEq,tblEq,count,idx,mem,kept⟩,⟨inner,saved,held⟩,raw⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have imageNow : ImageLoaded b m := loaded e z.safe
  have ok199 : canonical (b+199#64) = true := e.targets 199 (by decide)
  have ok229 : canonical (b+229#64) = true := e.targets 229 (by decide)
  have ok236 : canonical (b+236#64) = true := e.targets 236 (by decide)
  simp only [BitVec.reduceOfNat, BitVec.lt_def, BitVec.reduceToNat] at sign limit
  simp [ptr,arg,table,read,BitVec.add_assoc] at pc live stack ptrEq tblEq count idx mem  inner saved held raw
  simp [Frame,AtPhase,AtNew,AtOld,AtCmp,Carry,Kept,Preserved,trace,Located,roll,phase,mark,ptr,arg,table,
      effect,load,store,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,previous,back,restart,
      OnStreamClose.X86_64.eqFlag,below,ShellSize.X86_64.trunc_quad,aboveEq,
      ShellSize.X86_64.multiplied,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      oldNegPath,sign,limit,key,ok199,ok229,ok236,pc,live,stack,ptrEq,tblEq,count,idx,mem,inner,saved,held,raw,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,BitVec.lt_def,imageNow]

end Libp2p.SortScore.X86_64
