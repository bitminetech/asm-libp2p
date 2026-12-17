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

theorem outboundRun (e : Boundary r b s q)
    (h : Frame b s t q m 69 i j ∧ t.regs.r10 = (q.rows i).flags) (z : Data s q xs m)
    (branch : q.need &&& 512 = 0)
    : ∃ u, Segment r b t (phase b s q i j outboundPath) u ∧ Frame b s u q m 95 i j := by
  apply runPhase e (xs:=outboundPath)
  obtain ⟨⟨pc,live,stack,ptrEq,argEq,pEq,cEq,idx,outCount,mem,kept⟩,held0⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have imageNow : ImageLoaded b m := loaded e z.full
  have ok95 : canonical (b+95#64) = true := e.targets 95 (by decide)
  have valueNeed := (z.transfer e).2.2.1
  have allowneed := e.sourceR _ _ (.need)
  simp [peers,column,arg,ptr,read,BitVec.add_assoc] at valueNeed allowneed
  try simp [Ne] at branch
  simp [ptr,arg,peers,column,read,BitVec.add_assoc] at pc live stack ptrEq argEq pEq cEq idx outCount mem  held0
  simp [Frame,Kept,Preserved,trace,Located,roll,phase,mark,ptr,arg,peers,column,
      effect,load,store,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,restart,
      OnStreamClose.X86_64.eqFlag,below,ShellSize.X86_64.trunc_quad,aboveEq,
      Slot.X86_64.trunc_double,Slot.low32,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      outboundPath,branch,valueNeed,allowneed,neFlag,logic_e,logic_ne,Size.mask,BitVec.and_allOnes,ok95,pc,live,stack,ptrEq,argEq,pEq,cEq,idx,outCount,mem,held0,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,imageNow]

theorem outboundOther (e : Boundary r b s q)
    (h : Frame b s t q m 69 i j ∧ t.regs.r10 = (q.rows i).flags) (z : Data s q xs m)
    (branch : ¬(q.need &&& 512 = 0))
    : ∃ u, Segment r b t (phase b s q i j outboundPath) u ∧ Frame b s u q m 82 i j ∧ u.regs.r10 = (q.rows i).flags := by
  apply runPhase e (xs:=outboundPath)
  obtain ⟨⟨pc,live,stack,ptrEq,argEq,pEq,cEq,idx,outCount,mem,kept⟩,held0⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have imageNow : ImageLoaded b m := loaded e z.full
  have ok95 : canonical (b+95#64) = true := e.targets 95 (by decide)
  have valueNeed := (z.transfer e).2.2.1
  have allowneed := e.sourceR _ _ (.need)
  simp [peers,column,arg,ptr,read,BitVec.add_assoc] at valueNeed allowneed
  try simp [Ne] at branch
  simp [ptr,arg,peers,column,read,BitVec.add_assoc] at pc live stack ptrEq argEq pEq cEq idx outCount mem  held0
  simp [Frame,Kept,Preserved,trace,Located,roll,phase,mark,ptr,arg,peers,column,
      effect,load,store,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,restart,
      OnStreamClose.X86_64.eqFlag,below,ShellSize.X86_64.trunc_quad,aboveEq,
      Slot.X86_64.trunc_double,Slot.low32,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      outboundPath,branch,valueNeed,allowneed,neFlag,logic_e,logic_ne,Size.mask,BitVec.and_allOnes,ok95,pc,live,stack,ptrEq,argEq,pEq,cEq,idx,outCount,mem,held0,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,imageNow]

end Libp2p.Candidates.X86_64
