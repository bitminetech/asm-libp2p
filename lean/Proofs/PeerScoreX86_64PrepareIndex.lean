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

def prepareIndexEvents (c : Call)  : List Observation :=
  [⟨c.base+57,3,none,none⟩,
   ⟨c.base+60,5,none,some (c.frame+48,8)⟩]

theorem prepareIndex (e : Boundary rights c s) (h : At c s t (c.base+57))
    (cur : Context c t)
    (inrdi : t.regs.rdi = c.a.peer) :
    ∃ u, Segment rights c.base t (prepareIndexEvents c) u ∧ At c s u (c.base+65) ∧
      u.mem = poke t.mem (c.frame+48) (c.a.peer-c.a.state) ∧
      Context c u := by
  have image := loaded e h.frame
  have zstate := cur.state
  have zpeer := cur.peer
  have zoutput := cur.output
  have grant18 := e.writes _ (.inl (c.localAt 48 (by decide) (by decide)))
  let path : List (Fin 182) := [17, 18]
  let u := roll t path
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get] at inrdi zstate zpeer zoutput grant18
  have proof : Located c.base t path ∧ trace t path = prepareIndexEvents c ∧
      (∀ o ∈ prepareIndexEvents c, permits rights o) ∧
      u.ms = none ∧ u.rip = (c.base+65) ∧ u.regs.rsp = c.frame ∧ u.mem = poke t.mem (c.frame+48) (c.a.peer-c.a.state) ∧
      kept t u ∧ (u.mxcsr >>> 7) &&& 63#32 = 63#32 ∧ mxcsrRC u.mxcsr = 0 ∧
      u.regs.r15 = t.regs.r15 ∧
      u.regs.rbx = t.regs.rbx ∧
      u.regs.r14 = t.regs.r14 := by
    simp [u,path,trace,Located,roll,effect,plus,load,store,callEffect,zero,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,permits,destination,
      Cpu.setXmm,Cpu.getXmm,Xmms.set,Xmms.get,kept,retained,BehaviourPenalty.X86_64.Masked,
      arith,compareLow,varithLow,varithCall,Size.bits,show (Size.q == Size.q) = true by decide,
      Binary64.add,Binary64.sub,Binary64.mul,ShellSize.X86_64.trunc_quad,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,MplexEmit.X86_64.belowEq,
      ScoreMeshLeave.X86_64.cmpBelow,Value.isZero,Cpu.setMdPair,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get,
      prepareIndexEvents,image,h.ipAt,h.stack,h.live,h.masked,h.rounding,inrdi,zstate,zpeer,zoutput,grant18]
  obtain ⟨loc,tr,ok,live,pc,sp,mem,keep,mask,rc,samestate,samepeer,sameoutput⟩ := proof
  have atEnd : At c s u (c.base+65) :=
    ⟨⟨live,by rw [mem];exact Same.writeAt e h.frame (.inl (c.localAt 48 (by decide) (by decide))) _,h.keep.trans keep,by rw [mem];exact Slots.writeAt e h.saved (k:=48) (by decide) (by decide) _,mask,rc⟩,pc,sp⟩
  have post : Context c u := ⟨samestate.trans cur.state,samepeer.trans cur.peer,sameoutput.trans cur.output⟩
  exact ⟨u,tr ▸ loc.run e.rightsCode (tr.symm ▸ ok),atEnd,mem,post⟩

end Libp2p.PeerScore.X86_64
