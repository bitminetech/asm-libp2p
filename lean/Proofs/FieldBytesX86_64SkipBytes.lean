import Proofs.FieldBytesX86_64Selection
namespace Libp2p.FieldBytes.X86_64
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

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


private def part : List (Fin 99) := [80,81,82,83,84,85,86,87,88,89,90,91]

private theorem firstSkipBytes {n : Nat} {o : Response} (e : Boundary r b s q)
    (inv : Inv b s t q n (.report o)) (d0 : o.found = 1) (d1 : o.key &&& 7 = 2) (d2 : o.key >>> 3 ≠ q.wanted) :
    Located b t part ∧ trace t part = part.map (event b s q 0) ∧
    (∀ x ∈ part.map (event b s q 0), permits r x) ∧ RestartReady b s (roll t part) q o := by
  obtain ⟨⟨live,stack,src,io⟩,⟨pc,found,key,value,len,idx⟩,mem,kept⟩ := inv
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have ok34 : canonical (b+34) = true := e.targets 34 (by decide)
  have count := e.fields.2.1
  have reload := e.count
  have wanted := e.wanted
  have rd := e.selector
  simp [ptr,arg,word,AtStage,read,write,BitVec.add_assoc] at live src io pc found key value len idx mem d0 d1 d2 stack rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx ok34 count reload wanted rd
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
      part,RestartReady,After,decidePath,noneFound,Handle.X86_64.shift,Slot.X86_64.advanced,restart,live,src,io,pc,found,key,value,len,idx,mem,d0,d1,d2,stack,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,ok34,count,reload,wanted,rd]
theorem simSkipBytes {n : Nat} {o : Response} (e : Boundary r b s q)
    (inv : Inv b s t q n (.report o)) (d0 : o.found = 1) (d1 : o.key &&& 7 = 2) (d2 : o.key >>> 3 ≠ q.wanted) :
    ∃ u, Segment r b t ((decidePath .skipBytes).map (event b s q 0)) u ∧ After b s u q o none := by
  obtain ⟨l,tr,p,mid⟩ := firstSkipBytes e inv d0 d1 d2
  have run := l.run e.code (by rw [tr];exact p)
  rw [tr] at run
  obtain ⟨u,last,done⟩ := resumeScan e mid
  refine ⟨u,?_,done⟩
  have hpath : decidePath .skipBytes = part ++ [92,7,8] := rfl
  rw [hpath,List.map_append]
  exact run.append last

end Libp2p.FieldBytes.X86_64
