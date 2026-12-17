import Proofs.MuxEndFrameX86_64Check
namespace Libp2p.MuxEndFrame.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem pathFin (e : Boundary r b s q)
    (live : q.live ≠ 0#64) (rst : q.flags &&& 8#64 = 0#64) (fin : q.flags &&& 4#64 ≠ 0#64) :
    Check r b s q := by
  have gdonePC := e.donePC
  have ginvokePC := e.invokePC
  have gcalleePC := e.calleePC
  have hit : ¬matched q := by simp [matched,live,rst,fin]
  have endFin : finish q := by simp [finish,live,rst,fin]
  have f0 := e.fields.connection
  have g0 := e.r0
  have w := e.w0
  have g1 := e.r1
  have f1 := saved e (arg s+184) (.inl rfl) e.fields.used
  have im := loaded e (changes e)
  have g2 := e.r2 live
  have f2 := saved e (conn (ptr s) q+1480) (.inr (.inl rfl)) (e.fields.flags live)
  have link := e.linkW (.inr endFin)
  have g3 := e.r3 endFin
  have f3 := saved e (arg s) (.inr (.inr rfl)) (e.fields.selected endFin)
  have child := e.finPC
  simp [ptr,arg,actions,frame,read,write,conn,slot,pending,detach,BitVec.sub_eq_add_neg,BitVec.add_assoc] at gdonePC ginvokePC gcalleePC f0 g0 w g1 f1 im g2 f2 link g3 f3 child
  simp [Check,path,entry,event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.sub_eq_add_neg,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,
      ShellSize.X86_64.trunc_quad,frame,linked,ptr,arg,actions,finLink,slot,
      BitVec.add_comm (word q.connection) s.regs.rdi,swap (word q.connection) s.regs.rdi,
      pending,detach,conn,
      live,rst,fin,hit,endFin,gdonePC,ginvokePC,gcalleePC,f0,g0,w,g1,f1,im,g2,f2,link,g3,f3,child]

end Libp2p.MuxEndFrame.X86_64
