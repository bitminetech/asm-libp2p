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

def enabledEvents (c : Call)  : List Observation :=
  [⟨c.base+43,8,some (c.a.state+920,8),none⟩,
   ⟨c.base+51,6,none,none⟩]

theorem enabled (e : Boundary rights c s) (h : At c s t (c.base+43))
    (cur : Context c t)
    (inrdi : t.regs.rdi = c.a.peer) :
    ∃ u, Segment rights c.base t (enabledEvents c) u ∧ At c s u (if c.a.q.scoring = 0 then c.base+733 else c.base+57) ∧
      u.mem = t.mem ∧
      Context c u ∧
      u.regs.rdi = c.a.peer := by
  have image := loaded e h.frame
  have zstate := cur.state
  have zpeer := cur.peer
  have zoutput := cur.output
  have perm15 := e.reads _ (.inr (.inl (e.geometry.headerRead (k:=920) (by decide))))
  have val15 := h.frame.wordAt e (e.geometry.headerRead (k:=920) (by decide))
  have data15 := val15.trans e.inputs.scoring
  have tgt16 := e.target 733 (by decide)
  let path : List (Fin 182) := [15, 16]
  let u := roll t path
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get] at inrdi zstate zpeer zoutput perm15 data15 tgt16
  have proof : Located c.base t path ∧ trace t path = enabledEvents c ∧
      (∀ o ∈ enabledEvents c, permits rights o) ∧
      u.ms = none ∧ u.rip = (if c.a.q.scoring = 0 then c.base+733 else c.base+57) ∧ u.regs.rsp = c.frame ∧ u.mem = t.mem ∧
      kept t u ∧ (u.mxcsr >>> 7) &&& 63#32 = 63#32 ∧ mxcsrRC u.mxcsr = 0 ∧
      u.regs.r15 = t.regs.r15 ∧
      u.regs.rbx = t.regs.rbx ∧
      u.regs.r14 = t.regs.r14 ∧
      u.regs.rdi = c.a.peer := by
    simp [u,path,trace,Located,roll,effect,plus,load,store,callEffect,zero,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,permits,destination,
      Cpu.setXmm,Cpu.getXmm,Xmms.set,Xmms.get,kept,retained,BehaviourPenalty.X86_64.Masked,
      arith,compareLow,varithLow,varithCall,Size.bits,show (Size.q == Size.q) = true by decide,
      Binary64.add,Binary64.sub,Binary64.mul,ShellSize.X86_64.trunc_quad,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,MplexEmit.X86_64.belowEq,
      ScoreMeshLeave.X86_64.cmpBelow,Value.isZero,Cpu.setMdPair,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get,
      enabledEvents,image,h.ipAt,h.stack,h.live,h.masked,h.rounding,inrdi,zstate,zpeer,zoutput,perm15,data15,tgt16]
    split <;> rename_i cond <;> simp [Binary64.less,cond,h.stack,h.masked,h.rounding,inrdi,zstate,zpeer,zoutput,perm15,data15]
  obtain ⟨loc,tr,ok,live,pc,sp,mem,keep,mask,rc,samestate,samepeer,sameoutput,out⟩ := proof
  have atEnd : At c s u (if c.a.q.scoring = 0 then c.base+733 else c.base+57) :=
    ⟨⟨live,by rw [mem];exact h.frame,h.keep.trans keep,by rw [mem];exact h.saved,mask,rc⟩,pc,sp⟩
  have post : Context c u := ⟨samestate.trans cur.state,samepeer.trans cur.peer,sameoutput.trans cur.output⟩
  exact ⟨u,tr ▸ loc.run e.rightsCode (tr.symm ▸ ok),atEnd,mem,post,out⟩

end Libp2p.PeerScore.X86_64
