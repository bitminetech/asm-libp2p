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

def preparePairEvents (c : Call) (_i : Nat) : List Observation :=
  [⟨c.base+183,3,none,none⟩,
   ⟨c.base+186,3,none,none⟩,
   ⟨c.base+189,5,none,some (c.frame+64,8)⟩]

theorem preparePair (e : Boundary rights c s) (h : At c s t (c.base+183))
    {i : Nat} (_hi : i < c.a.q.topicCount)
    (cur : Cursor c t i) :
    ∃ u, Segment rights c.base t (preparePairEvents c i) u ∧ At c s u (c.base+194) ∧
      u.mem = poke t.mem (c.frame+64) (word c.a.index) ∧
      Cursor c u i ∧
      u.regs.rsi = word i := by
  have image := loaded e h.frame
  have zstate := cur.state
  have zpeer := cur.peer
  have zoutput := cur.output
  have zindex := cur.index
  have ztopic := cur.topic
  have zlimit := cur.limit
  have grant47 := e.writes _ (.inl (c.localAt 64 (by decide) (by decide)))
  let path : List (Fin 182) := [45, 46, 47]
  let u := roll t path
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get] at zstate zpeer zoutput zindex ztopic zlimit grant47
  have proof : Located c.base t path ∧ trace t path = preparePairEvents c i ∧
      (∀ o ∈ preparePairEvents c i, permits rights o) ∧
      u.ms = none ∧ u.rip = (c.base+194) ∧ u.regs.rsp = c.frame ∧ u.mem = poke t.mem (c.frame+64) (word c.a.index) ∧
      kept t u ∧ (u.mxcsr >>> 7) &&& 63#32 = 63#32 ∧ mxcsrRC u.mxcsr = 0 ∧
      u.regs.r15 = t.regs.r15 ∧
      u.regs.rbx = t.regs.rbx ∧
      u.regs.r14 = t.regs.r14 ∧
      u.regs.rbp = t.regs.rbp ∧
      u.regs.r12 = t.regs.r12 ∧
      u.regs.r13 = t.regs.r13 ∧
      u.regs.rsi = word i := by
    simp [u,path,trace,Located,roll,effect,plus,load,store,callEffect,zero,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,permits,destination,
      Cpu.setXmm,Cpu.getXmm,Xmms.set,Xmms.get,kept,retained,BehaviourPenalty.X86_64.Masked,
      arith,compareLow,varithLow,varithCall,Size.bits,show (Size.q == Size.q) = true by decide,
      Binary64.add,Binary64.sub,Binary64.mul,ShellSize.X86_64.trunc_quad,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,MplexEmit.X86_64.belowEq,
      ScoreMeshLeave.X86_64.cmpBelow,Value.isZero,Cpu.setMdPair,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get,
      preparePairEvents,image,h.ipAt,h.stack,h.live,h.masked,h.rounding,zstate,zpeer,zoutput,zindex,ztopic,zlimit,grant47]
  obtain ⟨loc,tr,ok,live,pc,sp,mem,keep,mask,rc,samestate,samepeer,sameoutput,sameindex,sametopic,samelimit,out⟩ := proof
  have atEnd : At c s u (c.base+194) :=
    ⟨⟨live,by rw [mem];exact Same.writeAt e h.frame (.inl (c.localAt 64 (by decide) (by decide))) _,h.keep.trans keep,by rw [mem];exact Slots.writeAt e h.saved (k:=64) (by decide) (by decide) _,mask,rc⟩,pc,sp⟩
  have post : Cursor c u i := ⟨⟨samestate.trans cur.state,samepeer.trans cur.peer,sameoutput.trans cur.output⟩,sameindex.trans cur.index,sametopic.trans cur.topic,samelimit.trans cur.limit⟩
  exact ⟨u,tr ▸ loc.run e.rightsCode (tr.symm ▸ ok),atEnd,mem,post,out⟩

end Libp2p.PeerScore.X86_64
