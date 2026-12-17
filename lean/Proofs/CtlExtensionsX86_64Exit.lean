import Proofs.CtlExtensionsX86_64Selection
namespace Libp2p.CtlExtensions.X86_64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem writeStable {m n : Mem} {P : Word → Prop} (h : Stable P m n) (p v : Word)
    (ok : ∀ a, Region p 8 a → P a) : Stable P m (write n p v) := by
  unfold write
  exact h.word ok

def EndCheck (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  let u := roll t (endPath (lastValue q))
  Located b t (endPath (lastValue q)) ∧ trace t (endPath (lastValue q)) = (endPath (lastValue q)).map (event b s q 0) ∧
  (∀ o ∈ (endPath (lastValue q)).map (event b s q 0), permits r o) ∧
  u.regs.rax = 0 ∧ u.mem = result s q ∧ Preserved s u

theorem finishCheck (fresh : ¬repeated q) (e : Boundary r b s q)
    (inv : EndReady b s t q (lastValue q)) :
    EndCheck r b s t q ∧ Stable (owned s q) s.mem (result s q) := by

  obtain ⟨⟨live,stack,_,io⟩,pc,value,mem,kept⟩ := inv
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have st0 : Stable (owned s q) s.mem s.mem := fun _ _ => rfl
  have flags := e.flags
  have selector := e.selector
  have ww0 := e.writeFlags
  have st1 := writeStable st0 (arg s+16) (marked q (lastValue q)) (fun _ x => actionPart 16 (by decide) x)
  have ok : canonical (b+400) = true := e.targets 400 (by decide)
  have rd := e.retR
  have link := st1.read (p:=s.regs.rsp) (fun p region hz => (e.separate p hz).2.2 region)
  have canonicalRet := e.canonicalRet

  have im0 := loaded e st0
  have im1 := loaded e st1
  refine ⟨?_,?_⟩
  case refine_2 =>
    unfold result reference
    rw [if_neg fresh]
    exact st1
  simp [ptr,arg,word,AtStage,read,write,BitVec.add_assoc,ret] at ok flags selector live io pc value mem ww0 rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx stack rd link canonicalRet
  simp [arg,write] at im0 im1
  by_cases h : lastValue q = 0#64 <;>
    simp [marked,h] at im1 link <;>
    simp [Begin,startPath,Inv,Frame,AtStage,Check,blockTrace,path,event,trace,Located,roll,Kept,
      effect,load,store,permits,observationAt,offsets,
      OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,OnStreamClose.X86_64.zero,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,below,unequal,
      ShellSize.X86_64.trunc_quad,aboveEq,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 2#64 = 2#64 by decide),
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,byteLoad,VarintGet.X86_64.shifted_regs,VarintGet.X86_64.shiftAmount,shiftKeeps,shiftKeeps9,shifted9_regs,back,
      EndCheck,endPath,Preserved,result,reference,marked,ok,fresh,h,flags,selector,Handle.X86_64.shift,Slot.X86_64.advanced,live,io,pc,value,mem,im0,im1,ww0,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,stack,rd,link,canonicalRet]

end Libp2p.CtlExtensions.X86_64
