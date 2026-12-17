import Proofs.MsTakeX86_64Invariant
namespace Libp2p.MsTake.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 200000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem back (s : Cpu) : jump45 s = s.setRipChecked (s.rip+18446744073709551573#64) := by
  simp [jump45,BitVec.add_assoc]

def Mid (b : Word) (s t : Cpu) (q : Request) (j k : Nat) (a : Word) (x : UInt8) :=
  Frame s t q j ∧ t.rip = b+92 ∧ t.regs.r10 = word k+1 ∧ t.regs.rcx = word (7*k) ∧
  t.regs.r11 = a ∧ t.regs.rax = x.toBitVec.setWidth 64 ∧ t.mem = data s q j ∧ Kept s t

def first : List (Fin 62) := [16,17,18,19,20,21,22,23]
def second : List (Fin 62) := [24,25,26,27]

theorem toMid {j : Nat} {k : Nat} {a : Word} {x : UInt8} (e : Boundary r b s q) (h : Fits q j)
    (inv : Inv b s t q j (.scan k a)) (early : k < 9) (inside : k < size q j) (byte : byteAt (prefixBytes q j) k = x.toBitVec) (test : ¬x.toNat < 128) :
    Located b t first ∧ trace t first = first.map (event b s q j k) ∧
    (∀ o ∈ first.map (event b s q j k), permits r o) ∧ Mid b s (roll t first) q j k a x := by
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
  have low : ¬x.toBitVec.toNat < 128 := test
  have cmp : 128 ≤ x.toNat := by omega
  have test' : ¬x.toNat < 128 := test
  have sh := shiftOk k early
  have ix := nextIndex k
  have incr := nextShift k
  simp [ptr,arg,actions,read,write,word,BitVec.add_assoc,AtStage,updated,finish,put,write,byteLoad,byteStore,byteAddress,byteAddress'] at live ps src io taken len stack pc idx shift acc mem im rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx ok14 ok63 ok108 ok116 ok143 ok194 ok198 ok203 readByte rd ix incr notTen low cmp byte sh
  simp [first,Mid,Begin,startPath,Inv,Frame,AtStage,updated,Check,blockTrace,path,event,trace,Located,roll,Kept,Outcome.code,
      effect,load,store,permits,observationAt,instructions,sites,offsets,
      OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,OnStreamClose.X86_64.zero,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,below,unequal,
      ShellSize.X86_64.trunc_quad,aboveEq,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 2#64 = 2#64 by decide),
      ptr,arg,actions,word,wideZero,wideMask,wideTen,bitHigh,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,VarintGet.X86_64.shifted_regs,VarintGet.X86_64.shiftAmount,shiftKeeps,back,AtStage,updated,finish,put,write,byteLoad,byteStore,byteAddress,byteAddress',
      live,ps,src,io,taken,len,stack,pc,idx,shift,acc,mem,im,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,ok14,ok63,ok108,ok116,ok143,ok194,ok198,ok203,check,readByte,rd,test',ix,incr,notTen,low,cmp,byte,sh]


theorem len24 : instructions[24]!.len = 4 := rfl
theorem len25 : instructions[25]!.len = 3 := rfl
theorem len26 : instructions[26]!.len = 3 := rfl
theorem len27 : instructions[27]!.len = 4 := rfl
theorem len28 : instructions[28]!.len = 2 := rfl

def Ready (b : Word) (s t : Cpu) (q : Request) (j k : Nat) (a : Word) :=
  Frame s t q j ∧ t.rip = b+106 ∧ t.regs.r10 = word (k+1) ∧ t.regs.rcx = word (7*(k+1)) ∧
  t.regs.r11 = a ∧ t.mem = data s q j ∧ Kept s t

theorem fromMid {j k : Nat} {a : Word} {x : UInt8} (e : Boundary r b s q) (h : Fits q j)
    (inv : Mid b s t q j k a x) (early : k < 9) :
    Located b t second ∧ trace t second = second.map (event b s q j k) ∧
    (∀ o ∈ second.map (event b s q j k), permits r o) ∧
    Ready b s (roll t second) q j k (VarintGet.addGroup x k a) := by
  obtain ⟨⟨live,ps,src,io,taken,len,stack⟩,pc,idx,shift,acc,rax,mem,kept⟩ := inv
  have im := loaded e (intoOwned (stateStable s h))
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have ok63 : canonical (b+63) = true := e.targets 63 (by decide)
  have sh := shiftOk k early
  have ix := nextIndex k
  have incr := nextShift k
  simp [ptr,arg,actions,read,write,word,BitVec.add_assoc] at live ps src io taken len stack pc idx shift acc rax mem im rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx ok63 sh ix incr
  simp [Ready,second,back,Begin,startPath,Inv,Frame,AtStage,updated,Check,blockTrace,path,event,trace,Located,roll,Kept,Outcome.code,
      effect,load,store,permits,observationAt,len24,len25,len26,len27,len28,offsets,
      OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,OnStreamClose.X86_64.zero,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,below,unequal,
      ShellSize.X86_64.trunc_quad,aboveEq,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 2#64 = 2#64 by decide),
      ptr,arg,actions,word,wideZero,wideMask,wideTen,bitHigh,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,VarintGet.X86_64.shifted_regs,VarintGet.X86_64.shiftAmount,shiftKeeps,finish,live,ps,src,io,taken,len,stack,pc,idx,shift,acc,rax,mem,im,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,ok63,sh,ix,incr]

theorem just28 (t : Cpu) : roll t [28] = jump45 t := by
  rw [roll,roll,effect,if_pos (by decide)]

theorem at28 (t : Cpu) (pc : t.rip = b+106) (ok63 : canonical (b+63#64) = true) :
    roll t [28] = t.setRip (b+63) := by
  rw [just28,back]
  simp [Cpu.setRipChecked,Cpu.setRip,pc,BitVec.add_assoc,ok63]

theorem obs28 (t : Cpu) (j k : Nat) (pc : t.rip = b+106) :
    trace t [28] = [event b s q j k 28] := by
  simp [trace,observationAt,event,pc,offsets,word]

theorem fromReady {j k : Nat} {a : Word} (e : Boundary r b s q) (h : Fits q j)
    (inv : Ready b s t q j k a) :
    ∃ u, Segment r b t [event b s q j k 28] u ∧ Inv b s u q j (.scan (k+1) a) := by
  obtain ⟨fr,pc,idx,shift,acc,mem,kept⟩ := inv
  have live := fr.1
  have im := loaded e (intoOwned (stateStable s h))
  have ok63 : canonical (b+63#64) = true := e.targets 63 (by decide)
  have lt : Located b t [28] := by simp [Located,offsets,pc,live,mem,im]
  have obs := obs28 (s:=s) (q:=q) t j k pc
  have run := lt.run e.code (by simp [obs,event,permits])
  rw [obs] at run
  refine ⟨_,run,?_⟩
  rw [at28 _ pc ok63]
  exact ⟨fr,⟨rfl,idx,shift,acc⟩,mem,kept⟩

theorem simAdvance {j : Nat} {k : Nat} {a : Word} {x : UInt8} (e : Boundary r b s q) (h : Fits q j)
    (inv : Inv b s t q j (.scan k a)) (early : k < 9) (inside : k < size q j) (byte : byteAt (prefixBytes q j) k = x.toBitVec) (test : ¬x.toNat < 128) :
    ∃ u, Segment r b t (blockTrace b s q ⟨.advance,j,k⟩) u ∧ Inv b s u q j (.scan (k+1) (VarintGet.addGroup x k a)) := by

  obtain ⟨l1,t1,p1,mid⟩ := toMid e h inv early inside byte test
  obtain ⟨l2,t2,p2,fin⟩ := fromMid e h mid early
  have one := l1.run e.code (by rw [t1];exact p1)
  have two := l2.run e.code (by rw [t2];exact p2)
  rw [t1] at one
  rw [t2] at two
  obtain ⟨u,last,done⟩ := fromReady e h fin
  refine ⟨u,?_,done⟩
  have hpath : path .advance = first ++ second ++ [28] := rfl
  simp only [blockTrace,hpath,List.map_append,List.map_cons,List.map_nil]
  exact (one.append two).append last

end Libp2p.MsTake.X86_64
