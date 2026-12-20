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

def readPairEvents (c : Call) (_i : Nat) : List Observation :=
  [⟨c.base+222,5,some (c.frame+80,8),none⟩,
   ⟨c.base+227,5,some (c.frame+64,8),none⟩,
   ⟨c.base+232,5,some (c.frame+72,8),none⟩,
   ⟨c.base+237,5,some (c.frame+88,8),none⟩,
   ⟨c.base+242,3,none,none⟩,
   ⟨c.base+245,5,none,some (c.frame+16,8)⟩]

theorem readPair (e : Boundary rights c s) (h : At c s t (c.base+222))
    {i : Nat} (_hi : i < c.a.q.topicCount)
    (cur : Cursor c t i)
    (val : peek t.mem (c.frame+80) = word (PeerTopicAt.slotOffset c.a.rows c.a.q.topicCount c.a.index i)) :
    ∃ u, Segment rights c.base t (readPairEvents c i) u ∧ At c s u (c.base+250) ∧
      u.mem = poke t.mem (c.frame+16) (c.a.cell i) ∧
      Cursor c u i := by
  have image := loaded e h.frame
  have zstate := cur.state
  have zpeer := cur.peer
  have zoutput := cur.output
  have zindex := cur.index
  have ztopic := cur.topic
  have zlimit := cur.limit
  have grant54 := e.reads _ (.inl (c.localAt 80 (by decide) (by decide)))
  have grant55 := e.reads _ (.inl (c.localAt 64 (by decide) (by decide)))
  have grant56 := e.reads _ (.inl (c.localAt 72 (by decide) (by decide)))
  have grant57 := e.reads _ (.inl (c.localAt 88 (by decide) (by decide)))
  have grant59 := e.writes _ (.inl (c.localAt 16 (by decide) (by decide)))
  have addr : word (PeerTopicAt.slotOffset c.a.rows c.a.q.topicCount c.a.index i) + c.a.state = c.a.cell i := BitVec.add_comm _ _
  simp [word,peek] at addr val
  let path : List (Fin 182) := [54, 55, 56, 57, 58, 59]
  let u := roll t path
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get] at zstate zpeer zoutput zindex ztopic zlimit grant54 grant55 grant56 grant57 grant59
  have proof : Located c.base t path ∧ trace t path = readPairEvents c i ∧
      (∀ o ∈ readPairEvents c i, permits rights o) ∧
      u.ms = none ∧ u.rip = (c.base+250) ∧ u.regs.rsp = c.frame ∧ u.mem = poke t.mem (c.frame+16) (c.a.cell i) ∧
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
      readPairEvents,image,h.ipAt,h.stack,h.live,h.masked,h.rounding,zstate,zpeer,zoutput,zindex,ztopic,zlimit,grant54,grant55,grant56,grant57,grant59,addr,val]
  obtain ⟨loc,tr,ok,live,pc,sp,mem,keep,mask,rc,samestate,samepeer,sameoutput,sameindex,sametopic,samelimit⟩ := proof
  have atEnd : At c s u (c.base+250) :=
    ⟨⟨live,by rw [mem];exact Same.writeAt e h.frame (.inl (c.localAt 16 (by decide) (by decide))) _,h.keep.trans keep,by rw [mem];exact Slots.writeAt e h.saved (k:=16) (by decide) (by decide) _,mask,rc⟩,pc,sp⟩
  have post : Cursor c u i := ⟨⟨samestate.trans cur.state,samepeer.trans cur.peer,sameoutput.trans cur.output⟩,sameindex.trans cur.index,sametopic.trans cur.topic,samelimit.trans cur.limit⟩
  exact ⟨u,tr ▸ loc.run e.rightsCode (tr.symm ▸ ok),atEnd,mem,post⟩

end Libp2p.PeerScore.X86_64
