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


theorem simOverflow {j : Nat} {a : Word} (e : Boundary r b s q) (h : Fits q j)
    (inv : Inv b s t q j (.scan 9 a)) (extra : 10 < size q j) (byte : byteAt (prefixBytes q j) 9 = 128 ∨ byteAt (prefixBytes q j) 9 = 129) :
    Check r b s t q ⟨.overflow,j,9⟩ j (.report none .invalid) := by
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
  have inside : 9 < size q j := by omega
  have check : ¬(size q j) % 18446744073709551616 ≤ 9 := by omega
  have readByte := savedByte e h 9 inside
  have rd := (e.saved 9 (Nat.lt_of_lt_of_le inside h.2))
  have nz : byteAt (prefixBytes q j) 9 ≠ 0 := by rcases byte with eq|eq <;> rw [eq] <;> decide
  have mask : byteAt (prefixBytes q j) 9 &&& 254 = 128 := by rcases byte with eq|eq <;> rw [eq] <;> decide
  have lenTest : word (size q j) ≠ 10 := by
    intro eq
    have t := congrArg BitVec.toNat eq
    simp [word,Nat.mod_eq_of_lt (show size q j < 2^64 by omega)] at t
    omega
  have plus : ptr s+33 = buffer (ptr s)+9 := by simp [buffer,BitVec.add_assoc]
  simp [ptr,arg,actions,read,write,word,BitVec.add_assoc,AtStage,updated,finish,put,write,byteLoad,byteStore,byteAddress,byteAddress'] at live ps src io taken len stack pc idx shift acc mem im rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx ok14 ok63 ok108 ok116 ok143 ok194 ok198 ok203 readByte rd nz mask lenTest plus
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
      live,ps,src,io,taken,len,stack,pc,idx,shift,acc,mem,im,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,ok14,ok63,ok108,ok116,ok143,ok194,ok198,ok203,check,readByte,rd,nz,mask,lenTest,plus]

end Libp2p.MsTake.X86_64
