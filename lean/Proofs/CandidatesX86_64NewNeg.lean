import Proofs.CandidatesX86_64Flow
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

theorem newNegRun (e : Boundary r b s q)
    (h : Frame b s t q m 183 i j ∧ t.regs.r10 = (q.rows i).score) (z : Data s q xs m)
    (sign : ¬((q.rows i).score < 0x8000000000000000)) (limit : ¬(0xfff0000000000000 < (q.rows i).score))
    : ∃ u, Segment r b t (phase b s q i j newNegPath) u ∧ Frame b s u q m 263 i j ∧ u.regs.r10 = key (-1) (q.rows i).score := by
  apply runPhase e (xs:=newNegPath)
  obtain ⟨⟨pc,live,stack,ptrEq,argEq,pEq,cEq,idx,outCount,mem,kept⟩,raw⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have imageNow : ImageLoaded b m := loaded e z.full
  have ok226 : canonical (b+226#64) = true := e.targets 226 (by decide)
  have ok256 : canonical (b+256#64) = true := e.targets 256 (by decide)
  have ok263 : canonical (b+263#64) = true := e.targets 263 (by decide)
  simp only [BitVec.reduceOfNat, BitVec.lt_def, BitVec.reduceToNat] at sign limit
  simp [ptr,arg,peers,column,read,BitVec.add_assoc] at pc live stack ptrEq argEq pEq cEq idx outCount mem  raw
  simp [Frame,Kept,Preserved,trace,Located,roll,phase,mark,ptr,arg,peers,column,
      effect,load,store,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,restart,
      OnStreamClose.X86_64.eqFlag,below,ShellSize.X86_64.trunc_quad,aboveEq,
      Slot.X86_64.trunc_double,Slot.low32,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      newNegPath,sign,limit,key,SortScore.key,ok226,ok256,ok263,pc,live,stack,ptrEq,argEq,pEq,cEq,idx,outCount,mem,raw,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,BitVec.lt_def,imageNow]

end Libp2p.Candidates.X86_64
