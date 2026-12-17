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


theorem simPush {j : Nat}  (e : Boundary r b s q) (h : Fits q j)
    (inv : Inv b s t q j (.outer)) (more : j < q.incoming.length) (room : size q j < q.capacity) :
    Check r b s t q ⟨.push,j,0⟩ (j+1) (.scan 0 0) := by
  obtain ⟨⟨live,ps,src,io,taken,len,stack⟩,pc,mem,kept⟩ := inv
  have st := intoOwned (stateStable s h)
  have im := loaded e st
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have ok14 : canonical (b+14) = true := e.targets 14 (by decide)
  have ok63 : canonical (b+63) = true := e.targets 63 (by decide)
  have ok143 : canonical (b+143) = true := e.targets 143 (by decide)
  have ok194 : canonical (b+194) = true := e.targets 194 (by decide)
  have ok198 : canonical (b+198) = true := e.targets 198 (by decide)
  have ok203 : canonical (b+203) = true := e.targets 203 (by decide)
  have sizeLim := smallSize e.valid h
  have countLim := e.valid.count
  have capLim := e.valid.capacity
  have jLim := h.1
  have cnt : word j < word q.incoming.length := by
    simp [word,BitVec.lt_def,Nat.mod_eq_of_lt (show j < 2^64 by omega),Nat.mod_eq_of_lt (show q.incoming.length < 2^64 by omega)]; omega
  have fitsCap : word (size q j) < word q.capacity := by
    simp [word,BitVec.lt_def,Nat.mod_eq_of_lt (show size q j < 2^64 by omega),Nat.mod_eq_of_lt (show q.capacity < 2^64 by omega)]; omega
  obtain ⟨capacity,count⟩ := stillInputs e h
  have readCount := e.count
  have readCap := e.capacity
  have fromSource := sourceByte e h more

  have rd := e.body j more
  have w := e.copy _ room
  have wlen := e.publish
  have st1 := byteStable st (.inl (copyPart s room)) (byteAt q.incoming j)
  have im1 := loaded e st1

  have nf := (Step.push more room).fits h
  have im2 := loaded e (intoOwned (stateStable s nf))
  have eqSize : word (size q (j+1)) = word (size q j)+1 := by
    rw [show size q (j+1) = size q j+1 by simp [size,Nat.add_assoc],word,BitVec.ofNat_add]; rfl
  have eqJ : word (j+1) = word j+1 := by rw [word,BitVec.ofNat_add]; rfl
  have next : data s q (j+1) = write (put (data s q j) (buffer (ptr s)+word (size q j)) (byteAt q.incoming j))
      (ptr s+8) (word (size q (j+1))) := by rw [data,fill]
  rw [next,eqSize] at im2
  simp [word,BitVec.lt_def,BitVec.toNat_sub] at cnt
  have cnt1 := Nat.not_le_of_lt cnt
  simp [word,BitVec.lt_def,BitVec.toNat_sub] at fitsCap
  have fitsCap1 := Nat.not_le_of_lt fitsCap
  simp [ptr,arg,actions,read,write,word,BitVec.add_assoc,AtStage,updated,finish,put,write,byteLoad,byteStore,byteAddress,byteAddress'] at live ps src io taken len stack pc mem im rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx ok14 ok63 ok143 ok194 ok198 ok203 capacity count readCap readCount fromSource rd w wlen im1 im2 eqSize eqJ next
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
      live,ps,src,io,taken,len,stack,pc,mem,im,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,ok14,ok63,ok143,ok194,ok198,ok203,cnt,fitsCap,capacity,count,readCap,readCount,fromSource,rd,w,wlen,im1,im2,eqSize,eqJ,next,cnt1,fitsCap1]

end Libp2p.MsTake.X86_64
