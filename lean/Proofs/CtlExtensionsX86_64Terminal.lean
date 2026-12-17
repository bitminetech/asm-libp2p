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


theorem simTerminal {n : Nat} {k : Word} {a : Word} {j : Nat} {x : UInt8} (e : Boundary r b s q) (_h : Fits q n)
    (inv : Inv prev b s t q n (.scan k j a)) (h0 : n < q.input.length) (h1 : byteAt q n = x.toBitVec) (h2 : j < 9) (h3 : x.toNat < 128) :
    Check prev r b s t q ⟨.terminal,n⟩ (n+1) (.parsed k (VarintGet.addGroup x j a)) := by
  obtain ⟨lastVal,⟨live,stack,src,io⟩,⟨pc,idx,len,key,shift,acc⟩,mem,kept⟩ := inv
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have ok139 : canonical (b+139) = true := e.targets 139 (by decide)
  have := e.valid.count
  unfold Fits at _h
  have check : word n < word q.input.length ↔ n < q.input.length := by
    rw [BitVec.lt_def]
    simp [word,Nat.mod_eq_of_lt (show n < 2^64 by omega),
      Nat.mod_eq_of_lt (show q.input.length < 2^64 by omega)]
  have reload := e.fields.2.1
  have grant := e.count
  have rd := e.body n h0
  have value := e.fields.2.2 n h0
  rw [h1] at value
  have ix := nextIndex n
  have early : word (7*j) ≠ 63 := by
    intro eq
    have := congrArg BitVec.toNat eq
    simp [word,Nat.mod_eq_of_lt (show 7*j < 2^64 by omega)] at this
    omega
  have test : x.toBitVec.toNat < 128 := h3
  have sh := shiftOk j h2
  simp [ptr,arg,word,AtStage,read,write,BitVec.add_assoc] at reload grant lastVal live stack src io pc idx len key shift acc mem rd value ix sh
  simp only [word] at early check
  have limitCase : ¬ q.input.length % 18446744073709551616 ≤ n % 18446744073709551616 := by omega
  simp [word] at h0 h1 h2 h3 ok139 early test
  simp [Begin,startPath,Inv,Frame,AtStage,Check,blockTrace,path,event,trace,Located,roll,Kept,
      effect,load,store,permits,observationAt,instructions,sites,offsets,
      OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,OnStreamClose.X86_64.zero,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,below,unequal,
      ShellSize.X86_64.trunc_quad,aboveEq,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 2#64 = 2#64 by decide),
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,byteLoad,VarintGet.X86_64.shifted_regs,VarintGet.X86_64.shiftAmount,shiftKeeps,shiftKeeps9,shiftKeeps10,shifted10_regs,shifted9_regs,back,
      reload,grant,lastVal,live,stack,src,io,pc,idx,len,key,shift,acc,mem,rd,value,ix,sh,h0,h1,h2,h3,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,ok139,check,early,test,limitCase]

end Libp2p.CtlExtensions.X86_64
