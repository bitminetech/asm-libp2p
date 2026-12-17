import Proofs.StreamKillX86_64Check
namespace Libp2p.StreamKill.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem pathReset (e : Boundary r b s q) (app : q.kind = 3#64) (showR : flags q &&& 128#64 ≠ 0#64) (openSide : flags q &&& 80#64 ≠ 80#64) (fit : ¬room q < 24#64) :
    Check r b s q := by
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,_⟩ := e.fields
  have gc75 := e.c75
  have gc130 := e.c130
  have gc148 := e.c148
  have gc160 := e.c160
  have glinkW := e.linkW
  have gslotR := e.slotR
  have gflagsR := e.flagsR
  have gkindR := e.kindR
  have gsizeR := e.sizeR
  have goffsetR := e.offsetR
  have gcountR := e.countR
  have ghandleR := e.handleR
  have gtargetR := e.targetR
  have gtagR := e.tagR
  have greasonR := e.reasonR
  have rev : cursor q + actions s = actions s + cursor q := BitVec.add_comm _ _
  obtain ⟨im1,im2,im3,im4,_⟩ := resetWrites e fit
  have gcountW := e.countW fit
  have gsizeW := e.sizeW fit
  have gkindW := e.kindW fit
  have gvalueW := e.valueW fit
  have bound : ¬(room q).toNat < 24 := fit
  simp [ptr,arg,actions,frame,read,write,BitVec.sub_eq_add_neg,BitVec.add_assoc] at f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 gc75 gc130 gc148 gc160 glinkW gslotR gflagsR gkindR gsizeR goffsetR gcountR ghandleR gtargetR gtagR greasonR rev im1 im2 im3 im4 gcountW gsizeW gkindW gvalueW
  simp [Check,path,entry,event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.sub_eq_add_neg,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,below,unequal,OnStreamClose.X86_64.eqFlag,
      ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 32#64 = 32#64 by decide),(show Value.trunc .d 12#64 = 12#64 by decide),
      (show Value.trunc .d 24#64 = 24#64 by decide),(show Value.trunc .d 15#64 = 15#64 by decide),frame,linked,ptr,arg,actions,swap (slot q) s.regs.rdi,swap (cursor q) s.regs.rdx,
      pending,emit,record,delivery,notice,show offset q + count q = cursor q from rfl,show extent q - cursor q = room q from rfl,
      app,showR,openSide,fit,bound,f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,gc75,gc130,gc148,gc160,glinkW,gslotR,gflagsR,gkindR,gsizeR,goffsetR,gcountR,ghandleR,gtargetR,gtagR,greasonR,rev,im1,im2,im3,im4,gcountW,gsizeW,gkindW,gvalueW]

end Libp2p.StreamKill.X86_64
