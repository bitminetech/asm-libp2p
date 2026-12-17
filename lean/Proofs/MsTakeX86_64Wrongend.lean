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


theorem simWrongend {j : Nat} {k : Nat} {v : Word} (e : Boundary r b s q) (h : Fits q j)
    (inv : Inv b s t q j (.check k v)) (nz : v ≠ 0) (room : ¬word q.capacity - word k < v) (done : ¬word (size q j) < v + word k) (pos : 0 < size q j) (last : byteAt (prefixBytes q j) (size q j - 1) ≠ 10) :
    Check r b s t q ⟨.wrongEnd,j,0⟩ j (.report (some k) .invalid) := by
  obtain ⟨⟨live,ps,src,io,taken,len,stack⟩,⟨pc,idx,acc⟩,mem,kept⟩ := inv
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
  have capacity := (stillInputs e h).1
  have readCap := e.capacity

  have lim := h.2
  have saved := reportStable s h (some k)
  have finalImage := loaded e saved
  have addr := lastAddress (ptr s) pos
  have rd := e.saved (size q j-1) (by omega)
  have savedByte := finalByte e h pos (word k)
  have ww := e.width
  have swap23 : ptr s + word (size q j) + 23 = ptr s + 23 + word (size q j) := by
    rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.add_comm (word (size q j))]
  rw [← swap23] at addr savedByte
  rw [addr] at savedByte
  simp [word,BitVec.lt_def,BitVec.toNat_sub] at room
  have room1 := Nat.not_lt_of_ge room
  simp [word,BitVec.lt_def,BitVec.toNat_sub] at done
  have done1 := Nat.not_lt_of_ge done
  simp [ptr,arg,actions,read,write,word,BitVec.add_assoc,AtStage,updated,finish,put,write,byteLoad,byteStore,byteAddress,byteAddress'] at live ps src io taken len stack pc idx acc mem im rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx ok14 ok63 ok108 ok116 ok143 ok194 ok198 ok203 nz pos last capacity readCap finalImage addr savedByte ww rd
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
      live,ps,src,io,taken,len,stack,pc,idx,acc,mem,im,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,ok14,ok63,ok108,ok116,ok143,ok194,ok198,ok203,nz,room,done,pos,last,capacity,readCap,finalImage,addr,savedByte,ww,rd,room1,done1]

end Libp2p.MsTake.X86_64
