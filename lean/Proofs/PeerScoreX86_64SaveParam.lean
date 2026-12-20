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

def saveParamEvents (c : Call) (_i : Nat) : List Observation :=
  [⟨c.base+175,3,none,none⟩,
   ⟨c.base+178,5,none,some (c.frame+8,8)⟩]

theorem saveParam (e : Boundary rights c s) (h : At c s t (c.base+175))
    {i : Nat} (_hi : i < c.a.q.topicCount)
    (cur : Cursor c t i)
    (inrax : t.regs.rax = word (Params.paramsOffset c.a.table i)) :
    ∃ u, Segment rights c.base t (saveParamEvents c i) u ∧ At c s u (c.base+183) ∧
      u.mem = poke t.mem (c.frame+8) (c.a.params i) ∧
      Cursor c u i := by
  have image := loaded e h.frame
  have zstate := cur.state
  have zpeer := cur.peer
  have zoutput := cur.output
  have zindex := cur.index
  have ztopic := cur.topic
  have zlimit := cur.limit
  have grant44 := e.writes _ (.inl (c.localAt 8 (by decide) (by decide)))
  have addr : word (Params.paramsOffset c.a.table i) + c.a.state = c.a.params i := BitVec.add_comm _ _
  simp [word] at addr
  let path : List (Fin 182) := [43, 44]
  let u := roll t path
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get] at inrax zstate zpeer zoutput zindex ztopic zlimit grant44
  have proof : Located c.base t path ∧ trace t path = saveParamEvents c i ∧
      (∀ o ∈ saveParamEvents c i, permits rights o) ∧
      u.ms = none ∧ u.rip = (c.base+183) ∧ u.regs.rsp = c.frame ∧ u.mem = poke t.mem (c.frame+8) (c.a.params i) ∧
      kept t u ∧ (u.mxcsr >>> 7) &&& 63#32 = 63#32 ∧ mxcsrRC u.mxcsr = 0 ∧
      u.regs.r15 = t.regs.r15 ∧
      u.regs.rbx = t.regs.rbx ∧
      u.regs.r14 = t.regs.r14 ∧
      u.regs.rbp = t.regs.rbp ∧
      u.regs.r12 = t.regs.r12 ∧
      u.regs.r13 = t.regs.r13 := by
    simp [u,path,trace,Located,roll,effect,plus,load,store,callEffect,zero,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,permits,destination,
      Cpu.setXmm,Cpu.getXmm,Xmms.set,Xmms.get,kept,retained,BehaviourPenalty.X86_64.Masked,
      arith,compareLow,varithLow,varithCall,Size.bits,show (Size.q == Size.q) = true by decide,
      Binary64.add,Binary64.sub,Binary64.mul,ShellSize.X86_64.trunc_quad,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,MplexEmit.X86_64.belowEq,
      ScoreMeshLeave.X86_64.cmpBelow,Value.isZero,Cpu.setMdPair,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get,
      saveParamEvents,image,h.ipAt,h.stack,h.live,h.masked,h.rounding,inrax,zstate,zpeer,zoutput,zindex,ztopic,zlimit,grant44,addr]
  obtain ⟨loc,tr,ok,live,pc,sp,mem,keep,mask,rc,samestate,samepeer,sameoutput,sameindex,sametopic,samelimit⟩ := proof
  have atEnd : At c s u (c.base+183) :=
    ⟨⟨live,by rw [mem];exact Same.writeAt e h.frame (.inl (c.localAt 8 (by decide) (by decide))) _,h.keep.trans keep,by rw [mem];exact Slots.writeAt e h.saved (k:=8) (by decide) (by decide) _,mask,rc⟩,pc,sp⟩
  have post : Cursor c u i := ⟨⟨samestate.trans cur.state,samepeer.trans cur.peer,sameoutput.trans cur.output⟩,sameindex.trans cur.index,sametopic.trans cur.topic,samelimit.trans cur.limit⟩
  exact ⟨u,tr ▸ loc.run e.rightsCode (tr.symm ▸ ok),atEnd,mem,post⟩

end Libp2p.PeerScore.X86_64
