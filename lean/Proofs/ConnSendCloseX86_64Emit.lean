import Proofs.ConnSendCloseX86_64Check
namespace Libp2p.ConnSendClose.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem emitPath (e : Boundary r b s q) (hc : ¬quic q) (hf : fits q) :
    Check r b s q := by
  obtain ⟨fl,sz,off,cnt,hd⟩ := e.fields
  have im := finishImage e
  obtain ⟨im1,im2,im3,im4,im5,rr5⟩ := emission e hf
  have rr := returnWord e
  have can := e.canonicalRet
  have gflags := e.flags
  have gsize := e.size
  have goffset := e.offset
  have gcount := e.count
  have ghandle := e.handle
  have gflagsW := e.flagsW
  have gc76 := e.c76
  have gc82 := e.c82
  have gcountW := e.countW hf
  have gsizeW := e.sizeW hf
  have gkindW := e.kindW hf
  have ghandleW := e.handleW hf
  simp [ret,read,write,BitVec.add_assoc] at fl sz off cnt hd im im1 im2 im3 im4 im5 rr5 gflags gsize goffset gcount ghandle gflagsW gc76 gc82 gcountW gsizeW gkindW ghandleW rr can
  have roomCheck := roomTest e.valid
  simp [word] at roomCheck
  simp [updated,pending,cleared,hc,hf] at im rr im1 im2 im3 im4 im5 rr5
  all_goals (simp [Check,path,route,events,Preserved,Kept,trace,Located,roll,effect,load,store,mark,clearBit,test,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,e.readReturn,
      e.c76,e.c82,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,
      PeerEvict.X86_64.above,PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,
      ShellSize.X86_64.trunc_quad,quicTest,revDest,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      e.flags,e.size,e.offset,e.count,e.handle,e.flagsW,e.countW hf,e.sizeW hf,e.kindW hf,e.handleW hf,
      status,reference,result,updated,cleared,pending,appendClose,counted,destination,roomEq e.valid,
      hc,hf,fl,sz,off,cnt,hd,im,im1,im2,im3,im4,im5,rr5,gflags,gsize,goffset,gcount,ghandle,gflagsW,gc76,gc82,gcountW,gsizeW,gkindW,ghandleW,rr,can,roomCheck])

end Libp2p.ConnSendClose.X86_64
