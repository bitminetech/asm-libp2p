import Proofs.CtlExtensionsX86_64Invariant
namespace Libp2p.CtlExtensions.X86_64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false

variable {prev : Word} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem simFixedLast {n : Nat} {k : Word} {a : Word} {j : Nat} {w : Nat} {x : UInt8} (e : Boundary r b s q) (_h : Fits q n)
    (inv : Inv prev b s t q n (.fixed k w j a)) (h0 : n < q.input.length) (h1 : byteAt q n = x.toBitVec) (h2 : j < 8) (h3 : j+1 = w) :
    Check prev r b s t q ⟨.fixedLast,n⟩ (n+1) (.report (scalarResult k (addByte x j a) (n+1))) := by
  obtain ⟨lastVal,⟨live,stack,src,io⟩,⟨pc,idx,len,key,shift,acc⟩,mem,kept⟩ := inv
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have ok292 : canonical (b+292) = true := e.targets 292 (by decide)
  have ok355 : canonical (b+355) = true := e.targets 355 (by decide)
  have rd := e.body n h0
  have value := e.fields.2.2 n h0
  rw [h1] at value
  have ix := nextIndex n
  have incr := nextByte j
  subst w
  have sh := shiftByte j h2
  simp [ptr,arg,word,AtStage,read,write,BitVec.add_assoc] at lastVal live stack src io pc idx len key shift acc mem rd value ix incr sh
  simp [word] at h0 h1 h2 ok292 ok355
  simp [Begin,startPath,Inv,Frame,AtStage,Check,blockTrace,path,event,trace,Located,roll,Kept,
      effect,load,store,permits,observationAt,instructions,sites,offsets,
      OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,OnStreamClose.X86_64.zero,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,below,unequal,
      ShellSize.X86_64.trunc_quad,aboveEq,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 2#64 = 2#64 by decide),
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,byteLoad,VarintGet.X86_64.shifted_regs,VarintGet.X86_64.shiftAmount,shiftKeeps,shiftKeeps9,shifted9_regs,back,
      lastVal,live,stack,src,io,pc,idx,len,key,shift,acc,mem,rd,value,ix,incr,sh,h0,h1,h2,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,ok292,ok355]

end Libp2p.CtlExtensions.X86_64
