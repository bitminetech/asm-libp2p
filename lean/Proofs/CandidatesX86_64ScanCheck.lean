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

theorem checkRun (e : Boundary r b s q)
    (h : Frame b s t q m 12 i j) (z : Data s q xs m)
    (branch : word i < word q.count)
    : ∃ u, Segment r b t (phase b s q i j checkPath) u ∧ Frame b s u q m 24 i j := by
  apply runPhase e (xs:=checkPath)
  obtain ⟨pc,live,stack,ptrEq,argEq,pEq,cEq,idx,outCount,mem,kept⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have imageNow : ImageLoaded b m := loaded e z.full
  have ok383 : canonical (b+383#64) = true := e.targets 383 (by decide)
  have valueCount := (z.transfer e).1
  have allowcount := e.sourceR _ _ (.count)
  simp [peers,column,arg,ptr,read,BitVec.add_assoc] at valueCount allowcount
  try simp [Ne,BitVec.lt_def] at branch
  have nle := Nat.not_le.mpr branch
  simp [ptr,arg,peers,column,read,BitVec.add_assoc] at pc live stack ptrEq argEq pEq cEq idx outCount mem
  simp [Frame,Kept,Preserved,trace,Located,roll,phase,mark,ptr,arg,peers,column,
      effect,load,store,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,restart,
      OnStreamClose.X86_64.eqFlag,below,ShellSize.X86_64.trunc_quad,aboveEq,
      Slot.X86_64.trunc_double,Slot.low32,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      checkPath,branch,valueCount,allowcount,BitVec.lt_def,neFlag,logic_e,logic_ne,nle,ok383,pc,live,stack,ptrEq,argEq,pEq,cEq,idx,outCount,mem,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,imageNow]

theorem checkOther (e : Boundary r b s q)
    (h : Frame b s t q m 12 i j) (z : Data s q xs m)
    (branch : ¬(word i < word q.count))
    : ∃ u, Segment r b t (phase b s q i j checkPath) u ∧ Frame b s u q m 383 i j := by
  apply runPhase e (xs:=checkPath)
  obtain ⟨pc,live,stack,ptrEq,argEq,pEq,cEq,idx,outCount,mem,kept⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have imageNow : ImageLoaded b m := loaded e z.full
  have ok383 : canonical (b+383#64) = true := e.targets 383 (by decide)
  have valueCount := (z.transfer e).1
  have allowcount := e.sourceR _ _ (.count)
  simp [peers,column,arg,ptr,read,BitVec.add_assoc] at valueCount allowcount
  try simp [Ne,BitVec.lt_def] at branch
  simp [ptr,arg,peers,column,read,BitVec.add_assoc] at pc live stack ptrEq argEq pEq cEq idx outCount mem
  simp [Frame,Kept,Preserved,trace,Located,roll,phase,mark,ptr,arg,peers,column,
      effect,load,store,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,restart,
      OnStreamClose.X86_64.eqFlag,below,ShellSize.X86_64.trunc_quad,aboveEq,
      Slot.X86_64.trunc_double,Slot.low32,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      checkPath,branch,valueCount,allowcount,BitVec.lt_def,neFlag,logic_e,logic_ne,ok383,pc,live,stack,ptrEq,argEq,pEq,cEq,idx,outCount,mem,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,imageNow]

end Libp2p.Candidates.X86_64
