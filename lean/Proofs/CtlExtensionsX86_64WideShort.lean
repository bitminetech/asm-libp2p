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


theorem simWideShort {n : Nat} {a : Word} (e : Boundary r b s q) (_h : Fits q n)
    (inv : Inv prev b s t q n (.parsed 0 a)) (h0 : ¬ a < 8) (_h1 : a &&& 7 ≠ 0) (_h2 : a &&& 7 ≠ 2) (h3 : a &&& 7 = 1) (h4 : word q.input.length - word n < 8) :
    Check prev r b s t q ⟨.wideShort,n⟩ 0 (.report invalid) := by
  obtain ⟨lastVal,⟨live,stack,src,io⟩,⟨pc,idx,len,key,acc⟩,mem,kept⟩ := inv
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have ok207 : canonical (b+207) = true := e.targets 207 (by decide)
  have ok311 : canonical (b+311) = true := e.targets 311 (by decide)
  have ok327 : canonical (b+327) = true := e.targets 327 (by decide)
  simp [ptr,arg,word,AtStage,read,write,BitVec.add_assoc] at lastVal live stack src io pc idx len key acc mem
  simp only [word] at h4
  have keyTest : ¬ a.toNat < 8 := h0
  have sizeTest := h4
  simp [BitVec.lt_def] at sizeTest
  simp [word] at h0 _h1 _h2 h3 h4 ok207 ok311 ok327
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
      lastVal,live,stack,src,io,pc,idx,len,key,acc,mem,h0,_h1,_h2,h3,h4,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,ok207,ok311,ok327,keyTest,sizeTest]

end Libp2p.CtlExtensions.X86_64
