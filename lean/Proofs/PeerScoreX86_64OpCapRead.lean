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

def opCapReadEvents (c : Call)  : List Observation :=
  [⟨c.base+553,9,some (c.a.state+1040,8),none⟩,
   ⟨c.base+562,4,none,none⟩]

theorem opCapRead (e : Boundary rights c s) (h : At c s t (c.base+553))
    (cur : Context c t)
    (in0 : low t .x0 = x) :
    ∃ u, Segment rights c.base t (opCapReadEvents c) u ∧ At c s u (c.base+566) ∧
      u.mem = t.mem ∧
      Context c u ∧
      low u .x0 = x ∧
      low u .x3 = c.a.q.cap ∧
      u.flags = Flags.fcmpFlags (fcmp binary64 x c.a.q.cap) t.flags := by
  have image := loaded e h.frame
  have zstate := cur.state
  have zpeer := cur.peer
  have zoutput := cur.output
  have perm132 := e.reads _ (.inr (.inl (e.geometry.headerRead (k:=1040) (by decide))))
  have val132 := h.frame.wordAt e (e.geometry.headerRead (k:=1040) (by decide))
  have data132 := val132.trans e.inputs.cap
  have flag := controlCmp t.mxcsr x c.a.q.cap
  try simp at flag
  let path : List (Fin 182) := [132, 133]
  let u := roll t path
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get] at in0 zstate zpeer zoutput perm132 data132
  have proof : Located c.base t path ∧ trace t path = opCapReadEvents c ∧
      (∀ o ∈ opCapReadEvents c, permits rights o) ∧
      u.ms = none ∧ u.rip = (c.base+566) ∧ u.regs.rsp = c.frame ∧ u.mem = t.mem ∧
      kept t u ∧ (u.mxcsr >>> 7) &&& 63#32 = 63#32 ∧ mxcsrRC u.mxcsr = 0 ∧
      u.regs.r15 = t.regs.r15 ∧
      u.regs.rbx = t.regs.rbx ∧
      u.regs.r14 = t.regs.r14 ∧
      low u .x0 = x ∧
      low u .x3 = c.a.q.cap ∧
      u.flags = Flags.fcmpFlags (fcmp binary64 x c.a.q.cap) t.flags := by
    simp [u,path,trace,Located,roll,effect,plus,load,store,callEffect,zero,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,permits,destination,
      Cpu.setXmm,Cpu.getXmm,Xmms.set,Xmms.get,kept,retained,BehaviourPenalty.X86_64.Masked,
      arith,compareLow,varithLow,varithCall,Size.bits,show (Size.q == Size.q) = true by decide,
      Binary64.add,Binary64.sub,Binary64.mul,ShellSize.X86_64.trunc_quad,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,MplexEmit.X86_64.belowEq,
      ScoreMeshLeave.X86_64.cmpBelow,Value.isZero,Cpu.setMdPair,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get,
      opCapReadEvents,image,h.ipAt,h.stack,h.live,h.masked,h.rounding,in0,zstate,zpeer,zoutput,perm132,data132,flag.1,flag.2.1,flag.2.2]
  obtain ⟨loc,tr,ok,live,pc,sp,mem,keep,mask,rc,samestate,samepeer,sameoutput,out⟩ := proof
  have atEnd : At c s u (c.base+566) :=
    ⟨⟨live,by rw [mem];exact h.frame,h.keep.trans keep,by rw [mem];exact h.saved,mask,rc⟩,pc,sp⟩
  have post : Context c u := ⟨samestate.trans cur.state,samepeer.trans cur.peer,sameoutput.trans cur.output⟩
  exact ⟨u,tr ▸ loc.run e.rightsCode (tr.symm ▸ ok),atEnd,mem,post,out⟩

end Libp2p.PeerScore.X86_64
