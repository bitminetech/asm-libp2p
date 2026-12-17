import Proofs.CtlIdontwantX86_64Flow
namespace Libp2p.CtlIdontwant.X86_64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 9500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}

open SeenFind (AtByte)
variable {left head : Word} {o : Response}

theorem chooseWrap (hwrap : head+1 = q.slots) (e : Boundary r b s q)
    (h : Pending b s t q m 427 o.next o.value o.length)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment r b t (phase b s q choosePath ++ phase b s q wrapPath) u ∧ Header b s u q m o head := by
  apply runPhase e (xs:=choosePath ++ wrapPath)
  obtain ⟨last,⟨live,stack,src,io⟩,pc,idx,value,len,mem,kept⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have rd : read m (arg s+48) = head := z.cursor
  have rdOk : r.read (arg s+48) 8 := (e.headerR 6 (by decide))
  have slots : read m (arg s+16) = q.slots := z.slots
  have slotsOk : r.read (arg s+16) 8 := (e.headerR 2 (by decide))
  have imageNow : ImageLoaded b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,read,write,BitVec.add_assoc] at hwrap rd rdOk slots slotsOk last live stack src io pc idx value len mem rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx
  simp [Inv,Frame,AtStage,blockTrace,path,event,trace,Located,roll,Kept,
      effect,load,store,permits,observationAt,instructions,sites,offsets,
      OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,OnStreamClose.X86_64.zero,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,below,unequal,
      ShellSize.X86_64.trunc_quad,aboveEq,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 2#64 = 2#64 by decide),
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,byteLoad,VarintGet.X86_64.shifted_regs,VarintGet.X86_64.shiftAmount,shiftKeeps,shiftKeeps9,shifted9_regs,back,
      CtlIdontwant.entry,bump,phase,choosePath,wrapPath,ShellSize.X86_64.multiplied,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,Header,imageNow,hwrap,rd,rdOk,slots,slotsOk,last,live,stack,src,io,pc,idx,value,len,mem,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx]

theorem chooseNext (hwrap : head+1 ≠ q.slots) (e : Boundary r b s q)
    (h : Pending b s t q m 427 o.next o.value o.length)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment r b t (phase b s q choosePath) u ∧ Header b s u q m o head := by
  apply runPhase e (xs:=choosePath)
  obtain ⟨last,⟨live,stack,src,io⟩,pc,idx,value,len,mem,kept⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have rd : read m (arg s+48) = head := z.cursor
  have rdOk : r.read (arg s+48) 8 := (e.headerR 6 (by decide))
  have slots : read m (arg s+16) = q.slots := z.slots
  have slotsOk : r.read (arg s+16) 8 := (e.headerR 2 (by decide))
  have ok458 : canonical (b+458) = true := e.targets _ (by decide)
  have imageNow : ImageLoaded b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,read,write,BitVec.add_assoc] at hwrap rd rdOk slots slotsOk ok458 last live stack src io pc idx value len mem rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx
  simp [Inv,Frame,AtStage,blockTrace,path,event,trace,Located,roll,Kept,
      effect,load,store,permits,observationAt,instructions,sites,offsets,
      OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,OnStreamClose.X86_64.zero,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,below,unequal,
      ShellSize.X86_64.trunc_quad,aboveEq,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 2#64 = 2#64 by decide),
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,byteLoad,VarintGet.X86_64.shifted_regs,VarintGet.X86_64.shiftAmount,shiftKeeps,shiftKeeps9,shifted9_regs,back,
      CtlIdontwant.entry,bump,phase,choosePath,wrapPath,ShellSize.X86_64.multiplied,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,Header,imageNow,hwrap,rd,rdOk,slots,slotsOk,ok458,last,live,stack,src,io,pc,idx,value,len,mem,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx]

theorem moveHead (e : Boundary r b s q)
    (h : Header b s t q m o head)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment r b t (phase b s q movePath) u ∧ Copying b s u q (write m (arg s+48) (bump q head)) 462 o.next o.value o.length (entry (ring s) head) := by
  apply runPhase e (xs:=movePath)
  obtain ⟨⟨⟨last,⟨live,stack,src,io⟩,pc,idx,value,len,mem,kept⟩,dst0⟩,advance⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have wr : r.write (arg s+48) 8 := (e.headerW 6 (by decide))
  have imageNow : ImageLoaded b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,read,write,BitVec.add_assoc] at wr last live stack src io pc idx value len mem dst0 advance rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx
  simp [Inv,Frame,AtStage,blockTrace,path,event,trace,Located,roll,Kept,
      effect,load,store,permits,observationAt,instructions,sites,offsets,
      OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,OnStreamClose.X86_64.zero,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,below,unequal,
      ShellSize.X86_64.trunc_quad,aboveEq,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 2#64 = 2#64 by decide),
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,byteLoad,VarintGet.X86_64.shifted_regs,VarintGet.X86_64.shiftAmount,shiftKeeps,shiftKeeps9,shifted9_regs,back,
      phase,movePath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,Header,imageNow,wr,last,live,stack,src,io,pc,idx,value,len,mem,dst0,advance,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx]


end Libp2p.CtlIdontwant.X86_64
