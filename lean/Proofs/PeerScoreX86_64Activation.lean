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

def activationEvents (c : Call) (i : Nat) : List Observation :=
  [⟨c.base+385,4,some (c.a.params i+88,8),none⟩,
   ⟨c.base+389,2,none,none⟩]

theorem activation (e : Boundary rights c s) (h : At c s t (c.base+385))
    {i : Nat} (hi : i < c.a.q.topicCount)
    (cur : Active c t i)
    (in2 : low t .x2 = x)
    (inr8 : t.regs.r8 = v) :
    ∃ u, Segment rights c.base t (activationEvents c i) u ∧ At c s u (if v ≤ (c.a.q.topic i).activation then c.base+431 else c.base+391) ∧
      u.mem = t.mem ∧
      Active c u i ∧
      low u .x2 = x := by
  have image := loaded e h.frame
  have zstate := cur.state
  have zpeer := cur.peer
  have zoutput := cur.output
  have zindex := cur.index
  have ztopic := cur.topic
  have zlimit := cur.limit
  have zparams := cur.params
  have zcell := cur.cell
  have perm96 := e.reads _ (.inr (.inl (e.geometry.paramsRead (k:=88) hi (by decide))))
  have val96 := h.frame.wordAt e (e.geometry.paramsRead (k:=88) hi (by decide))
  have data96 := val96.trans (e.inputs.topic i hi).activation
  have tgt97 := e.target 431 (by decide)
  let path : List (Fin 182) := [96, 97]
  let u := roll t path
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get] at in2 inr8 zstate zpeer zoutput zindex ztopic zlimit zparams zcell perm96 data96 tgt97
  have proof : Located c.base t path ∧ trace t path = activationEvents c i ∧
      (∀ o ∈ activationEvents c i, permits rights o) ∧
      u.ms = none ∧ u.rip = (if v ≤ (c.a.q.topic i).activation then c.base+431 else c.base+391) ∧ u.regs.rsp = c.frame ∧ u.mem = t.mem ∧
      kept t u ∧ (u.mxcsr >>> 7) &&& 63#32 = 63#32 ∧ mxcsrRC u.mxcsr = 0 ∧
      u.regs.r15 = t.regs.r15 ∧
      u.regs.rbx = t.regs.rbx ∧
      u.regs.r14 = t.regs.r14 ∧
      u.regs.rbp = t.regs.rbp ∧
      u.regs.r12 = t.regs.r12 ∧
      u.regs.r13 = t.regs.r13 ∧
      u.regs.r11 = t.regs.r11 ∧
      u.regs.r10 = t.regs.r10 ∧
      low u .x2 = x := by
    simp [u,path,trace,Located,roll,effect,plus,load,store,callEffect,zero,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,permits,destination,
      Cpu.setXmm,Cpu.getXmm,Xmms.set,Xmms.get,kept,retained,BehaviourPenalty.X86_64.Masked,
      arith,compareLow,varithLow,varithCall,Size.bits,show (Size.q == Size.q) = true by decide,
      Binary64.add,Binary64.sub,Binary64.mul,ShellSize.X86_64.trunc_quad,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,MplexEmit.X86_64.belowEq,
      ScoreMeshLeave.X86_64.cmpBelow,Value.isZero,Cpu.setMdPair,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get,
      activationEvents,image,h.ipAt,h.stack,h.live,h.masked,h.rounding,in2,inr8,zstate,zpeer,zoutput,zindex,ztopic,zlimit,zparams,zcell,perm96,data96,tgt97]
    split <;> rename_i cond <;> simp [Binary64.less,cond,h.stack,h.masked,h.rounding,in2,inr8,zstate,zpeer,zoutput,zindex,ztopic,zlimit,zparams,zcell,perm96,data96]
  obtain ⟨loc,tr,ok,live,pc,sp,mem,keep,mask,rc,samestate,samepeer,sameoutput,sameindex,sametopic,samelimit,sameparams,samecell,out⟩ := proof
  have atEnd : At c s u (if v ≤ (c.a.q.topic i).activation then c.base+431 else c.base+391) :=
    ⟨⟨live,by rw [mem];exact h.frame,h.keep.trans keep,by rw [mem];exact h.saved,mask,rc⟩,pc,sp⟩
  have post : Active c u i := ⟨⟨⟨samestate.trans cur.state,samepeer.trans cur.peer,sameoutput.trans cur.output⟩,sameindex.trans cur.index,sametopic.trans cur.topic,samelimit.trans cur.limit⟩,sameparams.trans cur.params,samecell.trans cur.cell⟩
  exact ⟨u,tr ▸ loc.run e.rightsCode (tr.symm ▸ ok),atEnd,mem,post,out⟩

end Libp2p.PeerScore.X86_64
