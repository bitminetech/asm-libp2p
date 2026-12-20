import Proofs.PeerScoreX86_64Flags
import Proofs.PeerScoreX86_64Slots
namespace Libp2p.PeerScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y v : Word}
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

open X86.SoftFloat
variable {a b d : Word}

def jumpIpEvents (c : Call)  : List Observation :=
  [⟨c.base+614,3,none,none⟩,
   ⟨c.base+617,4,none,none⟩,
   ⟨c.base+621,5,none,none⟩,
   ⟨c.base+626,5,none,some (c.frame-8,8)⟩]

theorem jumpIp (e : Boundary rights c s) (h : At c s t (c.base+614))
    (cur : Context c t) :
    ∃ u, Segment rights c.base t (jumpIpEvents c) u ∧ Via c s u (c.count) ∧
      u.mem = poke t.mem (c.frame-8) (c.base+631) ∧
      Context c u ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.a.peer+96 ∧
      u.regs.rdx = c.frame+40 := by
  have image := loaded e h.frame
  have zstate := cur.state
  have zpeer := cur.peer
  have zoutput := cur.output
  have linkW := e.linkWrite
  have pcOk := e.countPC
  have lk := e.linkWrite
  simp [Call.count,BitVec.sub_eq_add_neg] at pcOk lk
  let path : List (Fin 182) := [146, 147, 148, 149]
  let u := roll t path
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get] at zstate zpeer zoutput linkW
  have proof : Located c.base t path ∧ trace t path = jumpIpEvents c ∧
      (∀ o ∈ jumpIpEvents c, permits rights o) ∧
      u.ms = none ∧ u.rip = (c.count) ∧ u.regs.rsp = c.frame-8 ∧ u.mem = poke t.mem (c.frame-8) (c.base+631) ∧
      kept t u ∧ (u.mxcsr >>> 7) &&& 63#32 = 63#32 ∧ mxcsrRC u.mxcsr = 0 ∧
      u.regs.r15 = t.regs.r15 ∧
      u.regs.rbx = t.regs.rbx ∧
      u.regs.r14 = t.regs.r14 ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.a.peer+96 ∧
      u.regs.rdx = c.frame+40 := by
    simp [u,path,trace,Located,roll,effect,plus,load,store,callEffect,zero,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,permits,destination,
      Cpu.setXmm,Cpu.getXmm,Xmms.set,Xmms.get,kept,retained,BehaviourPenalty.X86_64.Masked,
      arith,compareLow,varithLow,varithCall,Size.bits,show (Size.q == Size.q) = true by decide,
      Binary64.add,Binary64.sub,Binary64.mul,ShellSize.X86_64.trunc_quad,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,MplexEmit.X86_64.belowEq,
      ScoreMeshLeave.X86_64.cmpBelow,Value.isZero,Cpu.setMdPair,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get,
      jumpIpEvents,image,h.ipAt,h.stack,h.live,h.masked,h.rounding,zstate,zpeer,zoutput,linkW,pcOk,lk,Call.count,BitVec.sub_eq_add_neg]
  obtain ⟨loc,tr,ok,live,pc,sp,mem,keep,mask,rc,samestate,samepeer,sameoutput,out⟩ := proof
  have atEnd : Via c s u (c.count) :=
    ⟨⟨live,by rw [mem];exact linkWriteSame e h.frame _,h.keep.trans keep,by rw [mem];exact Saved.link e h.saved _,mask,rc⟩,pc,sp⟩
  have post : Context c u := ⟨samestate.trans cur.state,samepeer.trans cur.peer,sameoutput.trans cur.output⟩
  exact ⟨u,tr ▸ loc.run e.rightsCode (tr.symm ▸ ok),atEnd,mem,post,out⟩


end Libp2p.PeerScore.X86_64
