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

def ReviewAt (b : Word) (s t : Cpu) (_q : Request) (m : Mem) :=
  t.rip = b+56 ∧ t.regs.rax = ring s ∧ ptr t = ptr s ∧ arg t = arg s ∧
  t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧ t.mem = m ∧ Kept s t

theorem disabled (off : q.slots = 0) (e : Boundary r b s q)
    :
    ∃ u, Segment r b s (phase b s q noSlotPath) u ∧ ExitAt b s u s.mem := by
  apply runPhase e (xs:=noSlotPath)
  have ok529 : canonical (b+529) = true := e.targets _ (by decide)
  have sl := e.slotsIn
  have slOk := e.headerR 2 (by decide)
  have imageNow : ImageLoaded b s.mem := e.codeImage
  simp [ptr,arg,ring,word,storage,source,read,write,BitVec.add_assoc] at ok529 off sl slOk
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
      phase,noSlotPath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,ReviewAt,Header,imageNow,ok529,off,sl,slOk]

theorem atLimit (off : q.slots ≠ 0) (full : ¬ q.count < q.maxMessages) (e : Boundary r b s q)
    :
    ∃ u, Segment r b s (phase b s q fullPath) u ∧ ExitAt b s u s.mem := by
  apply runPhase e (xs:=fullPath)
  have ok529 : canonical (b+529) = true := e.targets _ (by decide)
  have sl := e.slotsIn
  have slOk := e.headerR 2 (by decide)
  have ct := e.countIn
  have lim := e.maxMessagesIn
  have ctOk := e.headerR 7 (by decide)
  have limOk := e.headerR 3 (by decide)
  rw [BitVec.lt_def] at full
  have cmp := Nat.le_of_not_lt full
  have imageNow : ImageLoaded b s.mem := e.codeImage
  simp [ptr,arg,ring,word,storage,source,read,write,BitVec.add_assoc] at ok529 off sl slOk full ct lim ctOk limOk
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
      phase,fullPath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,ReviewAt,Header,imageNow,cmp,ok529,off,sl,slOk,full,ct,lim,ctOk,limOk]

theorem countOne (off : q.slots ≠ 0) (full : q.count < q.maxMessages) (e : Boundary r b s q)
    :
    ∃ u, Segment r b s (phase b s q countedPath) u ∧ Review b s u q (write s.mem (arg s+56) (q.count+1)) := by
  apply runPhase e (xs:=countedPath)
  have sl := e.slotsIn
  have slOk := e.headerR 2 (by decide)
  have ct := e.countIn
  have lim := e.maxMessagesIn
  have ctOk := e.headerR 7 (by decide)
  have limOk := e.headerR 3 (by decide)
  have wr := e.headerW 7 (by decide)
  rw [BitVec.lt_def] at full
  have cmp := Nat.not_le.mpr full
  have imageNow : ImageLoaded b s.mem := e.codeImage
  simp [ptr,arg,ring,word,storage,source,read,write,BitVec.add_assoc] at off sl slOk full ct lim ctOk limOk wr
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
      phase,countedPath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,ReviewAt,Header,imageNow,cmp,off,sl,slOk,full,ct,lim,ctOk,limOk,wr]

theorem available (nz : left ≠ 0) (e : Boundary r b s q)
    (h : Review b s t q m)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment r b t (phase b s q checkPath) u ∧ ReviewAt b s u q m := by
  apply runPhase e (xs:=checkPath)
  obtain ⟨pc,last,ptr0,io,live,stack,mem,kept⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have rd : read m (arg s+32) = left := z.budget
  have rdOk : r.read (arg s+32) 8 := (e.headerR 4 (by decide))
  have imageNow : ImageLoaded b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,read,write,BitVec.add_assoc] at nz rd rdOk pc last ptr0 io live stack mem rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx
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
      phase,checkPath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,ReviewAt,Header,imageNow,nz,rd,rdOk,pc,last,ptr0,io,live,stack,mem,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx]

theorem depleted (nz : left = 0) (e : Boundary r b s q)
    (h : Review b s t q m)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment r b t (phase b s q checkPath) u ∧ ExitAt b s u m := by
  apply runPhase e (xs:=checkPath)
  obtain ⟨pc,last,ptr0,io,live,stack,mem,kept⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have ok529 : canonical (b+529) = true := e.targets _ (by decide)
  have rd : read m (arg s+32) = left := z.budget
  have rdOk : r.read (arg s+32) 8 := (e.headerR 4 (by decide))
  have imageNow : ImageLoaded b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,read,write,BitVec.add_assoc] at nz ok529 rd rdOk pc last ptr0 io live stack mem rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx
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
      phase,checkPath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,ReviewAt,Header,imageNow,nz,ok529,rd,rdOk,pc,last,ptr0,io,live,stack,mem,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx]

theorem startParser (e : Boundary r b s q)
    (h : ReviewAt b s t q m)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment r b t (phase b s q initPath) u ∧ Inv (ring s) b {s with mem := m} u q 0 .initial := by
  apply runPhase e (xs:=initPath)
  obtain ⟨pc,last,ptr0,io,live,stack,mem,kept⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have rd : read m (arg s) = word q.offset := by simpa [storage,word] using z.offset
  have rdOk : r.read (arg s) 8 := (by simpa [word] using e.headerR 0 (by decide))
  have len : read m (arg s+8) = word q.input.length := z.size
  have lenOk : r.read (arg s+8) 8 := (e.headerR 1 (by decide))
  have imageNow : ImageLoaded b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,read,write,BitVec.add_assoc] at rd rdOk len lenOk pc last ptr0 io live stack mem rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx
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
      phase,initPath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,ReviewAt,Header,imageNow,rd,rdOk,len,lenOk,pc,last,ptr0,io,live,stack,mem,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx]


end Libp2p.CtlIdontwant.X86_64
