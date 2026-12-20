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

def testPenaltyEvents (c : Call)  : List Observation :=
  [⟨c.base+683,8,some (c.a.peer+128,8),none⟩,
   ⟨c.base+691,9,some (c.a.state+1024,8),none⟩,
   ⟨c.base+700,4,none,none⟩,
   ⟨c.base+704,2,none,none⟩]

theorem testPenalty (e : Boundary rights c s) (h : At c s t (c.base+683))
    (cur : Context c t)
    (in0 : low t .x0 = x) :
    ∃ u, Segment rights c.base t (testPenaltyEvents c) u ∧ At c s u (if Binary64.less .x86_64 c.a.q.behaviourThreshold c.a.q.behaviour then c.base+706 else c.base+737) ∧
      u.mem = t.mem ∧
      Context c u ∧
      low u .x0 = x ∧
      low u .x1 = c.a.q.behaviour ∧
      low u .x2 = c.a.q.behaviourThreshold := by
  have image := loaded e h.frame
  have zstate := cur.state
  have zpeer := cur.peer
  have zoutput := cur.output
  have perm161 := e.reads _ (.inr (.inl (e.geometry.peerRead (k:=128) (n:=8) (by decide))))
  have val161 := h.frame.wordAt e (e.geometry.peerRead (k:=128) (n:=8) (by decide))
  have data161 := val161.trans e.inputs.behaviour
  have perm162 := e.reads _ (.inr (.inl (e.geometry.headerRead (k:=1024) (by decide))))
  have val162 := h.frame.wordAt e (e.geometry.headerRead (k:=1024) (by decide))
  have data162 := val162.trans e.inputs.behaviourThreshold
  have flag := controlCmp t.mxcsr c.a.q.behaviour c.a.q.behaviourThreshold
  try simp at flag
  have tgt164 := e.target 737 (by decide)
  let path : List (Fin 182) := [161, 162, 163, 164]
  let u := roll t path
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get] at in0 zstate zpeer zoutput perm161 data161 perm162 data162 tgt164
  have proof : Located c.base t path ∧ trace t path = testPenaltyEvents c ∧
      (∀ o ∈ testPenaltyEvents c, permits rights o) ∧
      u.ms = none ∧ u.rip = (if Binary64.less .x86_64 c.a.q.behaviourThreshold c.a.q.behaviour then c.base+706 else c.base+737) ∧ u.regs.rsp = c.frame ∧ u.mem = t.mem ∧
      kept t u ∧ (u.mxcsr >>> 7) &&& 63#32 = 63#32 ∧ mxcsrRC u.mxcsr = 0 ∧
      u.regs.r15 = t.regs.r15 ∧
      u.regs.rbx = t.regs.rbx ∧
      u.regs.r14 = t.regs.r14 ∧
      low u .x0 = x ∧
      low u .x1 = c.a.q.behaviour ∧
      low u .x2 = c.a.q.behaviourThreshold := by
    simp [u,path,trace,Located,roll,effect,plus,load,store,callEffect,zero,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,permits,destination,
      Cpu.setXmm,Cpu.getXmm,Xmms.set,Xmms.get,kept,retained,BehaviourPenalty.X86_64.Masked,
      arith,compareLow,varithLow,varithCall,Size.bits,show (Size.q == Size.q) = true by decide,
      Binary64.add,Binary64.sub,Binary64.mul,ShellSize.X86_64.trunc_quad,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,MplexEmit.X86_64.belowEq,
      ScoreMeshLeave.X86_64.cmpBelow,Value.isZero,Cpu.setMdPair,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get,
      testPenaltyEvents,image,h.ipAt,h.stack,h.live,h.masked,h.rounding,in0,zstate,zpeer,zoutput,perm161,data161,perm162,data162,tgt164,flag.1,flag.2.1,flag.2.2]
    split <;> rename_i cond <;> simp [Binary64.less,cond,h.stack,h.masked,h.rounding,flag.1,flag.2.1,flag.2.2,in0,zstate,zpeer,zoutput,perm161,data161,perm162,data162]
  obtain ⟨loc,tr,ok,live,pc,sp,mem,keep,mask,rc,samestate,samepeer,sameoutput,out⟩ := proof
  have atEnd : At c s u (if Binary64.less .x86_64 c.a.q.behaviourThreshold c.a.q.behaviour then c.base+706 else c.base+737) :=
    ⟨⟨live,by rw [mem];exact h.frame,h.keep.trans keep,by rw [mem];exact h.saved,mask,rc⟩,pc,sp⟩
  have post : Context c u := ⟨samestate.trans cur.state,samepeer.trans cur.peer,sameoutput.trans cur.output⟩
  exact ⟨u,tr ▸ loc.run e.rightsCode (tr.symm ▸ ok),atEnd,mem,post,out⟩

end Libp2p.PeerScore.X86_64
