import Proofs.MsTakeX86_64Invariant
namespace Libp2p.MsTake.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem simTerminal {j : Nat} {k : Nat} {a : Word} {x : UInt8} (e : Boundary r b s q) (h : Fits q j)
    (inv : Inv b s t q j (.scan k a)) (early : k < 9) (inside : k < size q j) (byte : byteAt (prefixBytes q j) k = x.toBitVec) (test : x.toNat < 128) :
    Check r b s t q ⟨.terminal,j,k⟩ j (.check (k+1) (VarintGet.addGroup x k a)) := by
  obtain ⟨⟨live,ps,src,io,taken,len,stack⟩,⟨pc,idx,shift,acc⟩,mem,kept⟩ := inv
  have st := intoOwned (stateStable s h)
  have im := loaded e st
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have ok14 : canonical (b+14) = true := e.targets 14 (by decide)
  have ok63 : canonical (b+63) = true := e.targets 63 (by decide)
  have ok108 : canonical (b+108) = true := e.targets 108 (by decide)
  have ok116 : canonical (b+116) = true := e.targets 116 (by decide)
  have ok143 : canonical (b+143) = true := e.targets 143 (by decide)
  have ok194 : canonical (b+194) = true := e.targets 194 (by decide)
  have ok198 : canonical (b+198) = true := e.targets 198 (by decide)
  have ok203 : canonical (b+203) = true := e.targets 203 (by decide)
  have sz := smallSize e.valid h
  have check : ¬(size q j) % 18446744073709551616 ≤ k % 18446744073709551616 := by omega
  have readByte := savedByte e h k inside
  have rd := (e.saved k (Nat.lt_of_lt_of_le inside h.2))
  have notTen : word k+1 ≠ 10 := by
    rw [← nextIndex]; intro eq
    have t := congrArg BitVec.toNat eq
    simp [word,Nat.mod_eq_of_lt (show k+1 < 2^64 by omega)] at t
    omega
  have low : x.toBitVec.toNat < 128 := test
  have cmp : ¬128 ≤ x.toBitVec.toNat := by omega
  have sh := shiftOk k early
  have ix := nextIndex k
  have incr := nextShift k
  have noMask := unmasked x.toBitVec low
  simp [ptr,arg,actions,read,write,word,BitVec.add_assoc,AtStage,updated,finish,put,write,byteLoad,byteStore,byteAddress,byteAddress'] at live ps src io taken len stack pc idx shift acc mem im rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx ok14 ok63 ok108 ok116 ok143 ok194 ok198 ok203 readByte rd ix incr notTen low cmp byte sh noMask
  simp [Begin,startPath,Inv,Frame,AtStage,updated,Check,blockTrace,path,event,trace,Located,roll,Kept,Outcome.code,
      effect,load,store,permits,observationAt,instructions,sites,offsets,
      OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,OnStreamClose.X86_64.zero,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,below,unequal,
      ShellSize.X86_64.trunc_quad,aboveEq,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 2#64 = 2#64 by decide),
      ptr,arg,actions,word,wideZero,wideMask,wideTen,bitHigh,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,VarintGet.X86_64.shifted_regs,VarintGet.X86_64.shiftAmount,shiftKeeps,jump45,AtStage,updated,finish,put,write,byteLoad,byteStore,byteAddress,byteAddress',
      live,ps,src,io,taken,len,stack,pc,idx,shift,acc,mem,im,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,ok14,ok63,ok108,ok116,ok143,ok194,ok198,ok203,check,readByte,rd,ix,incr,notTen,low,cmp,byte,sh,noMask]

end Libp2p.MsTake.X86_64
