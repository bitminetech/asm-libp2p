import Proofs.PeerScoreX86_64Flags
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

def opTimeReadEvents (c : Call) (i : Nat) : List Observation :=
  [⟨c.base+341,6,some (c.a.params i+24,8),none⟩,
   ⟨c.base+347,4,none,none⟩]

theorem opTimeRead (e : Boundary rights c s) (h : At c s t (c.base+341))
    {i : Nat} (hi : i < c.a.q.topicCount)
    (cur : Active c t i)
    (in2 : low t .x2 = v)
    (inr8 : t.regs.r8 = b)
    (in0 : low t .x0 = x) :
    ∃ u, Segment rights c.base t (opTimeReadEvents c i) u ∧ At c s u (c.base+351) ∧
      u.mem = t.mem ∧
      Active c u i ∧
      low u .x2 = v ∧
      u.regs.r8 = b ∧
      low u .x0 = x ∧
      low u .x1 = (c.a.q.topic i).timeCap ∧
      u.flags = Flags.fcmpFlags (fcmp binary64 x (c.a.q.topic i).timeCap) t.flags := by
  have image := loaded e h.frame
  have zstate := cur.state
  have zpeer := cur.peer
  have zoutput := cur.output
  have zindex := cur.index
  have ztopic := cur.topic
  have zlimit := cur.limit
  have zparams := cur.params
  have zcell := cur.cell
  have perm84 := e.reads _ (.inr (.inl (e.geometry.paramsRead (k:=24) hi (by decide))))
  have val84 := h.frame.wordAt e (e.geometry.paramsRead (k:=24) hi (by decide))
  have data84 := val84.trans (e.inputs.topic i hi).timeCap
  have flag := controlCmp t.mxcsr x (c.a.q.topic i).timeCap
  try simp at flag
  let path : List (Fin 182) := [84, 85]
  let u := roll t path
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get] at in2 inr8 in0 zstate zpeer zoutput zindex ztopic zlimit zparams zcell perm84 data84
  have proof : Located c.base t path ∧ trace t path = opTimeReadEvents c i ∧
      (∀ o ∈ opTimeReadEvents c i, permits rights o) ∧
      u.ms = none ∧ u.rip = (c.base+351) ∧ u.regs.rsp = c.frame ∧ u.mem = t.mem ∧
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
      low u .x0 = x ∧
      low u .x1 = (c.a.q.topic i).timeCap ∧
      u.flags = Flags.fcmpFlags (fcmp binary64 x (c.a.q.topic i).timeCap) t.flags := by
    simp [u,path,trace,Located,roll,effect,plus,load,store,callEffect,zero,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,permits,destination,
      Cpu.setXmm,Cpu.getXmm,Xmms.set,Xmms.get,kept,retained,BehaviourPenalty.X86_64.Masked,
      arith,compareLow,varithLow,varithCall,Size.bits,show (Size.q == Size.q) = true by decide,
      Binary64.add,Binary64.sub,Binary64.mul,ShellSize.X86_64.trunc_quad,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,MplexEmit.X86_64.belowEq,
      ScoreMeshLeave.X86_64.cmpBelow,Value.isZero,Cpu.setMdPair,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get,
      opTimeReadEvents,image,h.ipAt,h.stack,h.live,h.masked,h.rounding,in2,inr8,in0,zstate,zpeer,zoutput,zindex,ztopic,zlimit,zparams,zcell,perm84,data84,flag.1,flag.2.1,flag.2.2]
  obtain ⟨loc,tr,ok,live,pc,sp,mem,keep,mask,rc,samestate,samepeer,sameoutput,sameindex,sametopic,samelimit,sameparams,samecell,out⟩ := proof
  have atEnd : At c s u (c.base+351) :=
    ⟨⟨live,by rw [mem];exact h.frame,h.keep.trans keep,by rw [mem];exact h.saved,mask,rc⟩,pc,sp⟩
  have post : Active c u i := ⟨⟨⟨samestate.trans cur.state,samepeer.trans cur.peer,sameoutput.trans cur.output⟩,sameindex.trans cur.index,sametopic.trans cur.topic,samelimit.trans cur.limit⟩,sameparams.trans cur.params,samecell.trans cur.cell⟩
  exact ⟨u,tr ▸ loc.run e.rightsCode (tr.symm ▸ ok),atEnd,mem,post,out⟩

end Libp2p.PeerScore.X86_64
