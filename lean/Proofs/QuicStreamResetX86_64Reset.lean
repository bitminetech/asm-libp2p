import Proofs.QuicStreamResetX86_64Check
namespace Libp2p.QuicStreamReset.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem pathReset (e : Boundary r b s q) (key : q.key < q.count) (index : q.index < q.count) (live : ¬q.live = 0#64) (id : q.id = q.event.stream) (spaceBound : ¬space q < 56#64) :
    Check r b s q := by
  have gdonePC := e.donePC
  have ginvokePC := e.invokePC
  have gcalleePC := e.calleePC
  obtain ⟨a0,a1,a2,a3,a45,a678⟩ := e.fields
  obtain ⟨a4,a5⟩ := a45 key index live
  have hit : matched q := ⟨key,index,live,id⟩
  obtain ⟨a6,a7,a8⟩ := a678 hit
  have link := e.linkW hit
  have roomEq : q.event.header.size - used q = space q := rfl
  have g2 := e.r0
  have f0 := a0
  have g3 := e.r1
  have f1 := a1
  have g4 := e.r2 key
  have f2 := a2 key
  have g5 := e.r3 key index
  have f3 := a3 key index
  have g6 := e.r4 key index live
  have f4 := a4
  have g7 := e.r5 key index live
  have f5 := a5
  have g8 := e.r6 hit
  have f6 := a6
  have g9 := e.r7 hit
  have f7 := a7
  have g10 := e.r8 hit
  have f8 := a8
  have w0 := e.w0 hit spaceBound
  have w1 := e.w1 hit spaceBound
  have w2 := e.w2 hit spaceBound
  have w3 := e.w3 hit spaceBound
  have w4 := e.w4 hit spaceBound
  obtain ⟨im1,im2,im3,im4,im5,_⟩ := eventWrites e spaceBound
  simp [ptr,arg,actions,frame,read,write,atList,dest,BitVec.sub_eq_add_neg,BitVec.add_assoc] at gdonePC ginvokePC gcalleePC link g2 f0 g3 f1 g4 f2 g5 f3 g6 f4 g7 f5 g8 f6 g9 f7 g10 f8 w0 w1 w2 w3 w4 im1 im2 im3 im4 im5
  have keyTest : ¬q.count.toNat ≤ q.key.toNat := by bv_omega
  have indexTest : ¬q.count.toNat ≤ q.index.toNat := by bv_omega
  have spaceTest : ¬(space q).toNat < 56 := spaceBound
  simp [Check,path,entry,event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.sub_eq_add_neg,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,below,unequal,
      ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 32#64 = 32#64 by decide),(show Value.trunc .d 12#64 = 12#64 by decide),
      (show Value.trunc .d 24#64 = 24#64 by decide),(show Value.trunc .d 15#64 = 15#64 by decide),frame,linked,ptr,arg,actions,aboveEq,keyTest,indexTest,spaceTest,OnStreamClose.X86_64.zero,
      (show Value.trunc .d 6#64 = 6#64 by decide),(show Value.trunc .d 0#64 = 0#64 by decide),
      BitVec.add_comm q.events s.regs.rdi,swap q.events s.regs.rdi,
      pending,notify,enqueue,atList,dest,
      key,index,live,id,spaceBound,hit,roomEq,gdonePC,ginvokePC,gcalleePC,link,g2,f0,g3,f1,g4,f2,g5,f3,g6,f4,g7,f5,g8,f6,g9,f7,g10,f8,w0,w1,w2,w3,w4,im1,im2,im3,im4,im5]

end Libp2p.QuicStreamReset.X86_64
