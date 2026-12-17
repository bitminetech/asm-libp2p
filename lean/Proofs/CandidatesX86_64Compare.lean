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

theorem scaled (p : Word) (i : Nat) : p + word i * 4#64 = cell p i := by
  exact congrArg (p + ·) (indexOffset i)

theorem narrow (x : Index) : Value.trunc .d (x.setWidth 64) = x.setWidth 64 := by
  rw [Slot.X86_64.trunc_double,Slot.low32,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]

theorem inc (i : Nat) : word i + 1#64 = word (i+1) := (succWord i).symm

theorem truncate (i : Nat) : (word i).setWidth 32 = BitVec.ofNat 32 i := by
  exact BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64) i

theorem cmpRun (e : Boundary r b s q)
    (h : Frame b s t q m 347 i j ∧ t.regs.r10 = key 18446744073709551615#64 (q.rows i).score ∧ t.regs.r11 = key 0#64 q.floor) (z : Data s q xs m)
    (branch : ¬(key 18446744073709551615#64 (q.rows i).score < key 0#64 q.floor))
    : ∃ u, Segment r b t (phase b s q i j cmpPath) u ∧ Frame b s u q m 352 i j := by
  apply runPhase e (xs:=cmpPath)
  obtain ⟨⟨pc,live,stack,ptrEq,argEq,pEq,cEq,idx,outCount,mem,kept⟩,held0,held1⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have imageNow : ImageLoaded b m := loaded e z.full
  have ok360 : canonical (b+360#64) = true := e.targets 360 (by decide)
  simp only [BitVec.lt_def] at branch
  simp [ptr,arg,peers,column,read,BitVec.add_assoc] at pc live stack ptrEq argEq pEq cEq idx outCount mem  held0 held1
  simp [Frame,Kept,Preserved,trace,Located,roll,phase,mark,ptr,arg,peers,column,
      effect,load,store,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,restart,
      OnStreamClose.X86_64.eqFlag,below,ShellSize.X86_64.trunc_quad,aboveEq,
      Slot.X86_64.trunc_double,Slot.low32,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      cmpPath,branch,BitVec.lt_def,neFlag,logic_e,logic_ne,ok360,pc,live,stack,ptrEq,argEq,pEq,cEq,idx,outCount,mem,held0,held1,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,imageNow]

theorem cmpOther (e : Boundary r b s q)
    (h : Frame b s t q m 347 i j ∧ t.regs.r10 = key 18446744073709551615#64 (q.rows i).score ∧ t.regs.r11 = key 0#64 q.floor) (z : Data s q xs m)
    (branch : (key 18446744073709551615#64 (q.rows i).score < key 0#64 q.floor))
    : ∃ u, Segment r b t (phase b s q i j cmpPath) u ∧ Frame b s u q m 360 i j := by
  apply runPhase e (xs:=cmpPath)
  obtain ⟨⟨pc,live,stack,ptrEq,argEq,pEq,cEq,idx,outCount,mem,kept⟩,held0,held1⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have imageNow : ImageLoaded b m := loaded e z.full
  have ok360 : canonical (b+360#64) = true := e.targets 360 (by decide)
  simp only [BitVec.lt_def] at branch
  simp [ptr,arg,peers,column,read,BitVec.add_assoc] at pc live stack ptrEq argEq pEq cEq idx outCount mem  held0 held1
  simp [Frame,Kept,Preserved,trace,Located,roll,phase,mark,ptr,arg,peers,column,
      effect,load,store,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,restart,
      OnStreamClose.X86_64.eqFlag,below,ShellSize.X86_64.trunc_quad,aboveEq,
      Slot.X86_64.trunc_double,Slot.low32,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      cmpPath,branch,BitVec.lt_def,neFlag,logic_e,logic_ne,ok360,pc,live,stack,ptrEq,argEq,pEq,cEq,idx,outCount,mem,held0,held1,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,imageNow]

end Libp2p.Candidates.X86_64
