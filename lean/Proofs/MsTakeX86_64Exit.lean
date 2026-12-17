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


def EndCheck (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  let u := roll t endPath
  Located b t endPath ∧ trace t endPath = endPath.map (event b s q 0 0) ∧
  (∀ o ∈ endPath.map (event b s q 0 0), permits r o) ∧
  u.regs.rax = 0 ∧ u.mem = result s q ∧ Preserved s u

theorem finishCheck (e : Boundary r b s q) (h : Fits q (reference q).taken)
    (inv : Inv b s t q (reference q).taken (.report (reference q).width (reference q).outcome)) :
    EndCheck r b s t q ∧ Stable (owned s q) s.mem (result s q) := by

  obtain ⟨⟨live,_,_,io,taken,_,stack⟩,⟨pc,outcome⟩,mem,kept⟩ := inv
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have st := reportStable s h (reference q).width
  have st1 := writeStable st (actions s+24) (word (reference q).taken) (fun _ x => actionPart 24 (by decide) x)
  have st2 := writeStable st1 (actions s+32) (reference q).outcome.code (fun _ x => actionPart 32 (by decide) x)
  have ww := e.taken
  have ww1 := e.outcome
  have rd := e.retR
  have link := st2.read (p:=s.regs.rsp) (fun p region hz => (e.separate p hz).2.2 region)
  have canonicalRet := e.canonicalRet

  have im := loaded e st
  have im1 := loaded e st1
  have im2 := loaded e st2
  refine ⟨?_,st2⟩
  simp [ptr,arg,actions,read,write,word,BitVec.add_assoc,updated,write,ret] at live io taken pc outcome mem im im1 im2 ww ww1 rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx stack rd link canonicalRet
  simp [Begin,startPath,Inv,Frame,AtStage,updated,Check,blockTrace,path,event,trace,Located,roll,Kept,
      effect,load,store,permits,observationAt,instructions,sites,offsets,
      OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,OnStreamClose.X86_64.zero,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,below,unequal,
      ShellSize.X86_64.trunc_quad,aboveEq,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 2#64 = 2#64 by decide),
      ptr,arg,actions,word,wideZero,wideMask,wideTen,bitHigh,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,VarintGet.X86_64.shifted_regs,VarintGet.X86_64.shiftAmount,shiftKeeps,jump45,EndCheck,endPath,updated,Preserved,write,result,layout,show fill put write s.mem (ptr s) q (reference q).taken = data s q (reference q).taken from rfl,
      live,io,taken,pc,outcome,mem,im,im1,im2,ww,ww1,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,stack,rd,link,canonicalRet]

end Libp2p.MsTake.X86_64
