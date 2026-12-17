import Proofs.PbNextX86_64Invariant
namespace Libp2p.PbNext.X86_64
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
  let u := roll t endPath
  Located b t endPath ∧ trace t endPath = endPath.map (event b s q 0) ∧
  (∀ o ∈ endPath.map (event b s q 0), permits r o) ∧
  u.regs.rax = 0 ∧ u.mem = result s q ∧ Preserved s u

theorem finishCheck {n : Nat} (e : Boundary r b s q)
    (inv : Inv b s t q n (.report (reference q))) :
    EndCheck r b s t q ∧ Stable (owned s q) s.mem (result s q) := by

  obtain ⟨⟨live,stack,_,io⟩,⟨pc,found,key,value,len,idx⟩,mem,kept⟩ := inv
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have st0 : Stable (owned s q) s.mem s.mem := fun _ _ => rfl
  have st1 := writeStable st0 (arg s) ((reference q).found) (fun _ x => actionPart 0 (by decide) (by simpa [word] using x))
  have ww0 := e.write0
  have st2 := writeStable st1 (arg s+8) ((reference q).key >>> 3) (fun _ x => actionPart 8 (by decide) x)
  have ww1 := e.write1
  have st3 := writeStable st2 (arg s+16) ((reference q).key &&& 7) (fun _ x => actionPart 16 (by decide) x)
  have ww2 := e.write2
  have st4 := writeStable st3 (arg s+24) ((reference q).value) (fun _ x => actionPart 24 (by decide) x)
  have ww3 := e.write3
  have st5 := writeStable st4 (arg s+32) ((reference q).length) (fun _ x => actionPart 32 (by decide) x)
  have ww4 := e.write4
  have st6 := writeStable st5 (arg s+40) ((reference q).next) (fun _ x => actionPart 40 (by decide) x)
  have ww5 := e.write5
  have rd := e.retR
  have link := st6.read (p:=s.regs.rsp) (fun p region hz => (e.separate p hz).2.2 region)
  have canonicalRet := e.canonicalRet

  have im0 := loaded e st0
  have im1 := loaded e st1
  have im2 := loaded e st2
  have im3 := loaded e st3
  have im4 := loaded e st4
  have im5 := loaded e st5
  have im6 := loaded e st6
  refine ⟨?_,?_⟩
  case refine_2 => unfold result layout;exact st6
  simp [ptr,arg,word,AtStage,read,write,BitVec.add_assoc,ret] at live io pc found key value len idx mem ww0 ww1 ww2 ww3 ww4 ww5 rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx stack rd link canonicalRet
  simp [arg,write] at im0 im1 im2 im3 im4 im5 im6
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
      EndCheck,endPath,Preserved,result,layout,Handle.X86_64.shift,Slot.X86_64.advanced,live,io,pc,found,key,value,len,idx,mem,im0,im1,im2,im3,im4,im5,im6,ww0,ww1,ww2,ww3,ww4,ww5,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,stack,rd,link,canonicalRet]

end Libp2p.PbNext.X86_64
