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

theorem ifFound {j : Nat} (cond : o.found = 1) (e : Boundary r b s q)
    (h : Inv (ring s) b {s with mem := m} t q j (.report o))
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment r b t (phase b s q absentPath) u ∧ Notice b s u q m o := by
  apply runPhase e (xs:=absentPath)
  obtain ⟨last,⟨live,stack,src,io⟩,⟨pc,found,key,value,len,idx⟩,mem,kept⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have imageNow : ImageLoaded b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,read,write,BitVec.add_assoc] at cond last live stack src io pc found key value len idx mem rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx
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
      phase,absentPath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,Header,imageNow,cond,last,live,stack,src,io,pc,found,key,value,len,idx,mem,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx]

theorem ifNotFound {j : Nat} (cond : ¬(o.found = 1)) (e : Boundary r b s q)
    (h : Inv (ring s) b {s with mem := m} t q j (.report o))
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment r b t (phase b s q absentPath) u ∧ ExitAt b s u m := by
  apply runPhase e (xs:=absentPath)
  obtain ⟨last,⟨live,stack,src,io⟩,⟨pc,found,key,value,len,idx⟩,mem,kept⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have ok529 : canonical (b+529) = true := e.targets _ (by decide)
  have imageNow : ImageLoaded b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,read,write,BitVec.add_assoc] at cond ok529 last live stack src io pc found key value len idx mem rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx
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
      phase,absentPath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,Header,imageNow,cond,ok529,last,live,stack,src,io,pc,found,key,value,len,idx,mem,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx]

theorem ifSelected (cond : o.key = 10) (e : Boundary r b s q)
    (h : Notice b s t q m o)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment r b t (phase b s q pickPath) u ∧ Pending b s u q m 402 o.next o.value o.length := by
  apply runPhase e (xs:=pickPath)
  obtain ⟨⟨last,⟨live,stack,src,io⟩,pc,idx,value,len,mem,kept⟩,key⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have imageNow : ImageLoaded b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,read,write,BitVec.add_assoc] at cond last live stack src io pc idx value len mem key rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx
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
      phase,pickPath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,Header,imageNow,cond,last,live,stack,src,io,pc,idx,value,len,mem,key,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx]

theorem ifNotSelected (cond : ¬(o.key = 10)) (e : Boundary r b s q)
    (h : Notice b s t q m o)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment r b t (phase b s q pickPath) u ∧ Waiting b s u q m 513 o.next := by
  apply runPhase e (xs:=pickPath)
  obtain ⟨⟨last,⟨live,stack,src,io⟩,pc,idx,value,len,mem,kept⟩,key⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have ok513 : canonical (b+513) = true := e.targets _ (by decide)
  have imageNow : ImageLoaded b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,read,write,BitVec.add_assoc] at cond ok513 last live stack src io pc idx value len mem key rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx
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
      phase,pickPath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,Header,imageNow,cond,ok513,last,live,stack,src,io,pc,idx,value,len,mem,key,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx]

theorem ifUsable (cond : o.length-1 < 32) (e : Boundary r b s q)
    (h : Pending b s t q m 414 o.next o.value o.length)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment r b t (phase b s q sizePath) u ∧ Pending b s u q m 427 o.next o.value o.length := by
  apply runPhase e (xs:=sizePath)
  obtain ⟨last,⟨live,stack,src,io⟩,pc,idx,value,len,mem,kept⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have br := cond
  simp [BitVec.lt_def] at br
  have br2 := Nat.not_le.mpr br
  have imageNow : ImageLoaded b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,read,write,BitVec.add_assoc] at cond last live stack src io pc idx value len mem rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx
  simp [Inv,Frame,AtStage,blockTrace,path,event,trace,Located,roll,Kept,
      br,br2,effect,load,store,permits,observationAt,instructions,sites,offsets,
      OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,OnStreamClose.X86_64.zero,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,below,unequal,
      ShellSize.X86_64.trunc_quad,aboveEq,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 2#64 = 2#64 by decide),
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,byteLoad,VarintGet.X86_64.shifted_regs,VarintGet.X86_64.shiftAmount,shiftKeeps,shiftKeeps9,shifted9_regs,back,
      phase,sizePath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,Header,imageNow,cond,last,live,stack,src,io,pc,idx,value,len,mem,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx]

theorem ifNotUsable (cond : ¬(o.length-1 < 32)) (e : Boundary r b s q)
    (h : Pending b s t q m 414 o.next o.value o.length)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment r b t (phase b s q sizePath) u ∧ Waiting b s u q m 503 o.next := by
  apply runPhase e (xs:=sizePath)
  obtain ⟨last,⟨live,stack,src,io⟩,pc,idx,value,len,mem,kept⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have ok503 : canonical (b+503) = true := e.targets _ (by decide)
  have br := cond
  simp [BitVec.lt_def] at br
  have imageNow : ImageLoaded b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,read,write,BitVec.add_assoc] at cond ok503 last live stack src io pc idx value len mem rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx
  simp [Inv,Frame,AtStage,blockTrace,path,event,trace,Located,roll,Kept,
      br,effect,load,store,permits,observationAt,instructions,sites,offsets,
      OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,OnStreamClose.X86_64.zero,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,below,unequal,
      ShellSize.X86_64.trunc_quad,aboveEq,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 2#64 = 2#64 by decide),
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,byteLoad,VarintGet.X86_64.shifted_regs,VarintGet.X86_64.shiftAmount,shiftKeeps,shiftKeeps9,shifted9_regs,back,
      phase,sizePath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,Header,imageNow,cond,ok503,last,live,stack,src,io,pc,idx,value,len,mem,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx]

theorem ifExhausted (cond : left = 0) (e : Boundary r b s q)
    (h : Waiting b s t q m 503 o.next)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment r b t (phase b s q testPath) u ∧ ExitAt b s u m := by
  apply runPhase e (xs:=testPath)
  obtain ⟨last,⟨live,stack,src,io⟩,pc,idx,mem,kept⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have ok529 : canonical (b+529) = true := e.targets _ (by decide)
  have rd : read m (arg s+32) = left := z.budget
  have rdOk : r.read (arg s+32) 8 := (e.headerR 4 (by decide))
  have imageNow : ImageLoaded b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,read,write,BitVec.add_assoc] at cond ok529 rd rdOk last live stack src io pc idx mem rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx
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
      phase,testPath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,Header,imageNow,cond,ok529,rd,rdOk,last,live,stack,src,io,pc,idx,mem,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx]

theorem ifNotExhausted (cond : ¬(left = 0)) (e : Boundary r b s q)
    (h : Waiting b s t q m 503 o.next)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment r b t (phase b s q testPath) u ∧ Waiting b s u q m 513 o.next := by
  apply runPhase e (xs:=testPath)
  obtain ⟨last,⟨live,stack,src,io⟩,pc,idx,mem,kept⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have rd : read m (arg s+32) = left := z.budget
  have rdOk : r.read (arg s+32) 8 := (e.headerR 4 (by decide))
  have imageNow : ImageLoaded b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,read,write,BitVec.add_assoc] at cond rd rdOk last live stack src io pc idx mem rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx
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
      phase,testPath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,Header,imageNow,cond,rd,rdOk,last,live,stack,src,io,pc,idx,mem,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx]


end Libp2p.CtlIdontwant.X86_64
