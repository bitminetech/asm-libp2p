import Proofs.StreamRemoteFinX86_64Check
namespace Libp2p.StreamRemoteFin.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem emitPath (e : Boundary r b s q) (hc : ¬closed q) (ha : q.kind = 3#64) (hr : reported q) (hf : fits q) :
    Check r b s q := by
  obtain ⟨fl,ki,sz,off,cnt,hd⟩ := e.fields
  have im := finishImage e
  have hm := isApp ha
  obtain ⟨im1,im2,im3,im4,im5,rr5⟩ := emission e hf
  have rr := returnWord e
  have can := e.canonicalRet
  have gflags := e.flags
  have gkind := e.kind
  have gsize := e.size
  have goffset := e.offset
  have gcount := e.count
  have ghandle := e.handle
  have gflagsW := e.flagsW
  have gc30 := e.c30
  have gc52 := e.c52
  have gc116 := e.c116
  have gc120 := e.c120
  have gc123 := e.c123
  have gcountW := e.countW hf
  have gsizeW := e.sizeW hf
  have gkindW := e.kindW hf
  have ghandleW := e.handleW hf
  simp [ret,read,write,BitVec.add_assoc] at fl ki sz off cnt hd im im1 im2 im3 im4 im5 rr5 gflags gkind gsize goffset gcount ghandle gflagsW gc30 gc52 gc116 gc120 gc123 gcountW gsizeW gkindW ghandleW rr can
  have test4 := sentTest q
  have test7 := reportTest q
  have roomCheck := roomTest e.valid
  simp [word] at roomCheck
  by_cases hs : sent q <;> simp [updated,marked,remote,hs,hm] at im test4 test7 rr im1 im2 im3 im4 im5 rr5
  all_goals (simp [Check,path,route,events,Preserved,Kept,trace,Located,roll,effect,load,store,mark,test,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,e.readReturn,
      e.c30,e.c52,e.c116,e.c120,e.c123,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,
      PeerEvict.X86_64.above,PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,
      ShellSize.X86_64.trunc_quad,closedTest,mirrorTest,revDest,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      e.flags,e.kind,e.size,e.offset,e.count,e.handle,e.flagsW,e.countW hf,e.sizeW hf,e.kindW hf,e.handleW hf,
      statusEq,reference,result,updated,appendEOF,counted,destination,roomEq e.valid,needEOF,
      hc,ha,hr,hf,hm,fl,ki,sz,off,cnt,hd,im,im1,im2,im3,im4,im5,rr5,gflags,gkind,gsize,goffset,gcount,ghandle,gflagsW,gc30,gc52,gc116,gc120,gc123,gcountW,gsizeW,gkindW,ghandleW,rr,can,test4,test7,hs,roomCheck,marked,remote])

end Libp2p.StreamRemoteFin.X86_64
