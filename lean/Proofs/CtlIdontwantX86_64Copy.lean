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

theorem byteStore (m : Mem) (p : Word) (x : Byte) :
    m.writeSize .b p (Value.trunc .b (x.setWidth 64)) = m.write p x := by
  rw [VarintPut.X86_64.write_byte]
  simp

theorem copyMore {cur x len dst : Word} (bound : x.toNat < q.input.length)
    (inside : ByteTarget (storage s q) q dst) (cond : len-1 ≠ 0) (e : Boundary r b s q)
    (h : Copying b s t q m 477 cur x len dst)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment r b t (phase b s q copyPath x dst) u ∧ Copying b s u q (putByte m dst (byteAt q x.toNat)) 477 cur (x+1) (len-1) (dst+1) := by
  apply runPhase e (xs:=copyPath)
  obtain ⟨⟨last,⟨live,stack,src,io⟩,pc,idx,value,len0,mem,kept⟩,dst0⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have rd := currentData e z x.toNat bound
  rw [show word x.toNat = x by simp [word]] at rd
  have rdOk := e.body x.toNat bound
  rw [show word x.toNat = x by simp [word]] at rdOk
  obtain ⟨h0,hh,k,hk,atDst⟩ := inside
  have wr := e.slotData h0 hh k hk
  change dst = entry (ring s) h0+16+word k at atDst
  rw [← atDst] at wr
  have inside : ByteTarget (storage s q) q dst := ⟨h0,hh,k,hk,atDst⟩
  have updated : ImageLoaded b (putByte m dst (byteAt q x.toNat)) := loaded e (z.push (laws e) inside (byteAt q x.toNat)).safe
  have ok477 : canonical (b+477) = true := e.targets _ (by decide)
  unfold putByte at updated
  have imageNow : ImageLoaded b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,read,write,BitVec.add_assoc] at ok477 rd rdOk wr updated cond last live stack src io pc idx value len0 mem dst0 rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx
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
      putByte,byteStore,phase,copyPath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,Header,imageNow,ok477,rd,rdOk,wr,updated,cond,last,live,stack,src,io,pc,idx,value,len0,mem,dst0,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx]

theorem copyLast {cur x len dst : Word} (bound : x.toNat < q.input.length)
    (inside : ByteTarget (storage s q) q dst) (cond : len-1 = 0) (e : Boundary r b s q)
    (h : Copying b s t q m 477 cur x len dst)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment r b t (phase b s q copyPath x dst) u ∧ Waiting b s u q (putByte m dst (byteAt q x.toNat)) 503 cur := by
  apply runPhase e (xs:=copyPath)
  obtain ⟨⟨last,⟨live,stack,src,io⟩,pc,idx,value,len0,mem,kept⟩,dst0⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have rd := currentData e z x.toNat bound
  rw [show word x.toNat = x by simp [word]] at rd
  have rdOk := e.body x.toNat bound
  rw [show word x.toNat = x by simp [word]] at rdOk
  obtain ⟨h0,hh,k,hk,atDst⟩ := inside
  have wr := e.slotData h0 hh k hk
  change dst = entry (ring s) h0+16+word k at atDst
  rw [← atDst] at wr
  have inside : ByteTarget (storage s q) q dst := ⟨h0,hh,k,hk,atDst⟩
  have updated : ImageLoaded b (putByte m dst (byteAt q x.toNat)) := loaded e (z.push (laws e) inside (byteAt q x.toNat)).safe
  unfold putByte at updated
  have imageNow : ImageLoaded b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,read,write,BitVec.add_assoc] at rd rdOk wr updated cond last live stack src io pc idx value len0 mem dst0 rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx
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
      putByte,byteStore,phase,copyPath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,Header,imageNow,rd,rdOk,wr,updated,cond,last,live,stack,src,io,pc,idx,value,len0,mem,dst0,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx]


end Libp2p.CtlIdontwant.X86_64
