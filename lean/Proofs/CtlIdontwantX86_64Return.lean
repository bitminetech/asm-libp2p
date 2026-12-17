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

theorem returnZero (e : Boundary r b s q)
    (h : ExitAt b s t m)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment r b t (phase b s q exitPath) u ∧ u.regs.rax = 0 ∧ u.mem = m ∧ Preserved s u := by
  apply runPhase e (xs:=exitPath)
  obtain ⟨pc,live,stack,mem,kept⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have rd := e.retR
  have link := Stable.read z.safe (p:=s.regs.rsp) (fun p region hz => (e.separate p hz).2.2 region)
  have can := e.canonicalRet
  unfold ret at can
  have imageNow : ImageLoaded b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,read,write,BitVec.add_assoc] at rd link can pc live stack mem rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx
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
      Preserved,phase,exitPath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,Header,imageNow,rd,link,can,pc,live,stack,mem,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx]


end Libp2p.CtlIdontwant.X86_64
