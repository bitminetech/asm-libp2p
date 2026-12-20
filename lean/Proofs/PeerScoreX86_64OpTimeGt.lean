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

def opTimeGtEvents (c : Call) (_i : Nat) : List Observation :=
  [⟨c.base+351,2,none,none⟩,
   ⟨c.base+353,2,none,none⟩,
   ⟨c.base+367,4,none,none⟩]

theorem opTimeGt (e : Boundary rights c s) (h : At c s t (c.base+351))
    {i : Nat} (_hi : i < c.a.q.topicCount)
    (cur : Active c t i)
    (in2 : low t .x2 = v)
    (inr8 : t.regs.r8 = b)
    (in0 : low t .x0 = x)
    (in1 : low t .x1 = y)
    {f : Flags} (fl : t.flags = Flags.fcmpFlags (fcmp binary64 x y) f)
    (order : fcmp binary64 x y = .gt) :
    ∃ u, Segment rights c.base t (opTimeGtEvents c i) u ∧ At c s u (c.base+371) ∧
      u.mem = t.mem ∧
      Active c u i ∧
      low u .x2 = v ∧
      u.regs.r8 = b ∧
      low u .x0 = Binary64.minimum .x86_64 x y := by
  have image := loaded e h.frame
  have zstate := cur.state
  have zpeer := cur.peer
  have zoutput := cur.output
  have zindex := cur.index
  have ztopic := cur.topic
  have zlimit := cur.limit
  have zparams := cur.params
  have zcell := cur.cell
  have ordered : fcmp binary64 x y ≠ .unord := by rw [order]; decide
  have unequal : fcmp binary64 x y ≠ .eq := by rw [order]; decide
  have answer := ScoreDelivery.X86_64.strict x y ordered unequal
  have mf := ScoreDelivery.X86_64.minFlags x y ordered
  have flag := controlCmp t.mxcsr x y
  try simp at flag
  have tgt86 := e.target 361 (by decide)
  have tgt87 := e.target 367 (by decide)
  let path : List (Fin 182) := [86, 87, 92]
  let u := roll t path
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get] at in2 inr8 in0 in1 zstate zpeer zoutput zindex ztopic zlimit zparams zcell tgt86 tgt87
  have proof : Located c.base t path ∧ trace t path = opTimeGtEvents c i ∧
      (∀ o ∈ opTimeGtEvents c i, permits rights o) ∧
      u.ms = none ∧ u.rip = (c.base+371) ∧ u.regs.rsp = c.frame ∧ u.mem = t.mem ∧
      kept t u ∧ (u.mxcsr >>> 7) &&& 63#32 = 63#32 ∧ mxcsrRC u.mxcsr = 0 ∧
      u.regs.r15 = t.regs.r15 ∧
      u.regs.rbx = t.regs.rbx ∧
      u.regs.r14 = t.regs.r14 ∧
      u.regs.rbp = t.regs.rbp ∧
      u.regs.r12 = t.regs.r12 ∧
      u.regs.r13 = t.regs.r13 ∧
      u.regs.r11 = t.regs.r11 ∧
      u.regs.r10 = t.regs.r10 ∧
      low u .x2 = v ∧
      u.regs.r8 = b ∧
      low u .x0 = Binary64.minimum .x86_64 x y := by
    simp [u,path,trace,Located,roll,effect,plus,load,store,callEffect,zero,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,permits,destination,
      Cpu.setXmm,Cpu.getXmm,Xmms.set,Xmms.get,kept,retained,BehaviourPenalty.X86_64.Masked,
      arith,compareLow,varithLow,varithCall,Size.bits,show (Size.q == Size.q) = true by decide,
      Binary64.add,Binary64.sub,Binary64.mul,ShellSize.X86_64.trunc_quad,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,MplexEmit.X86_64.belowEq,
      ScoreMeshLeave.X86_64.cmpBelow,Value.isZero,Cpu.setMdPair,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get,
      opTimeGtEvents,image,h.ipAt,h.stack,h.live,h.masked,h.rounding,in2,inr8,in0,in1,zstate,zpeer,zoutput,zindex,ztopic,zlimit,zparams,zcell,tgt86,tgt87,flag.1,flag.2.1,flag.2.2,Cc.eval,Flags.fcmpFlags,takeMin,vminmaxLow,vminmaxFlags,order,Binary64.minimum,mf,fl,answer]
  obtain ⟨loc,tr,ok,live,pc,sp,mem,keep,mask,rc,samestate,samepeer,sameoutput,sameindex,sametopic,samelimit,sameparams,samecell,out⟩ := proof
  have atEnd : At c s u (c.base+371) :=
    ⟨⟨live,by rw [mem];exact h.frame,h.keep.trans keep,by rw [mem];exact h.saved,mask,rc⟩,pc,sp⟩
  have post : Active c u i := ⟨⟨⟨samestate.trans cur.state,samepeer.trans cur.peer,sameoutput.trans cur.output⟩,sameindex.trans cur.index,sametopic.trans cur.topic,samelimit.trans cur.limit⟩,sameparams.trans cur.params,samecell.trans cur.cell⟩
  exact ⟨u,tr ▸ loc.run e.rightsCode (tr.symm ▸ ok),atEnd,mem,post,out⟩

end Libp2p.PeerScore.X86_64
