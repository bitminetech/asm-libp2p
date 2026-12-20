import Proofs.PeerScoreX86_64Flags
import Proofs.ScoreDeliveryX86_64Min
import Proofs.ScoreDeliveryX86_64Number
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

def opCapGtEvents (c : Call)  : List Observation :=
  [⟨c.base+566,2,none,none⟩,
   ⟨c.base+568,2,none,none⟩,
   ⟨c.base+582,4,none,none⟩]

theorem opCapGt (e : Boundary rights c s) (h : At c s t (c.base+566))
    (cur : Context c t)
    (in0 : low t .x0 = x)
    (in3 : low t .x3 = y)
    {f : Flags} (fl : t.flags = Flags.fcmpFlags (fcmp binary64 x y) f)
    (order : fcmp binary64 x y = .gt) :
    ∃ u, Segment rights c.base t (opCapGtEvents c) u ∧ At c s u (c.base+586) ∧
      u.mem = t.mem ∧
      Context c u ∧
      low u .x0 = Binary64.minimum .x86_64 x y := by
  have image := loaded e h.frame
  have zstate := cur.state
  have zpeer := cur.peer
  have zoutput := cur.output
  have ordered : fcmp binary64 x y ≠ .unord := by rw [order]; decide
  have unequal : fcmp binary64 x y ≠ .eq := by rw [order]; decide
  have answer := ScoreDelivery.X86_64.strict x y ordered unequal
  have mf := ScoreDelivery.X86_64.minFlags x y ordered
  have flag := controlCmp t.mxcsr x y
  try simp at flag
  have tgt134 := e.target 576 (by decide)
  have tgt135 := e.target 582 (by decide)
  let path : List (Fin 182) := [134, 135, 140]
  let u := roll t path
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get] at in0 in3 zstate zpeer zoutput tgt134 tgt135
  have proof : Located c.base t path ∧ trace t path = opCapGtEvents c ∧
      (∀ o ∈ opCapGtEvents c, permits rights o) ∧
      u.ms = none ∧ u.rip = (c.base+586) ∧ u.regs.rsp = c.frame ∧ u.mem = t.mem ∧
      kept t u ∧ (u.mxcsr >>> 7) &&& 63#32 = 63#32 ∧ mxcsrRC u.mxcsr = 0 ∧
      u.regs.r15 = t.regs.r15 ∧
      u.regs.rbx = t.regs.rbx ∧
      u.regs.r14 = t.regs.r14 ∧
      low u .x0 = Binary64.minimum .x86_64 x y := by
    simp [u,path,trace,Located,roll,effect,plus,load,store,callEffect,zero,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,permits,destination,
      Cpu.setXmm,Cpu.getXmm,Xmms.set,Xmms.get,kept,retained,BehaviourPenalty.X86_64.Masked,
      arith,compareLow,varithLow,varithCall,Size.bits,show (Size.q == Size.q) = true by decide,
      Binary64.add,Binary64.sub,Binary64.mul,ShellSize.X86_64.trunc_quad,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,MplexEmit.X86_64.belowEq,
      ScoreMeshLeave.X86_64.cmpBelow,Value.isZero,Cpu.setMdPair,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get,
      opCapGtEvents,image,h.ipAt,h.stack,h.live,h.masked,h.rounding,in0,in3,zstate,zpeer,zoutput,tgt134,tgt135,flag.1,flag.2.1,flag.2.2,Cc.eval,Flags.fcmpFlags,takeMin,vminmaxLow,vminmaxFlags,order,Binary64.minimum,mf,fl,answer]
  obtain ⟨loc,tr,ok,live,pc,sp,mem,keep,mask,rc,samestate,samepeer,sameoutput,out⟩ := proof
  have atEnd : At c s u (c.base+586) :=
    ⟨⟨live,by rw [mem];exact h.frame,h.keep.trans keep,by rw [mem];exact h.saved,mask,rc⟩,pc,sp⟩
  have post : Context c u := ⟨samestate.trans cur.state,samepeer.trans cur.peer,sameoutput.trans cur.output⟩
  exact ⟨u,tr ▸ loc.run e.rightsCode (tr.symm ▸ ok),atEnd,mem,post,out⟩

end Libp2p.PeerScore.X86_64
