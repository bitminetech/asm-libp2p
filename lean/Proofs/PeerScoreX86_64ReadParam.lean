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

def readParamEvents (c : Call) (_i : Nat) : List Observation :=
  [⟨c.base+146,5,some (c.frame+72,8),none⟩,
   ⟨c.base+151,5,some (c.frame+64,8),none⟩,
   ⟨c.base+156,5,some (c.frame+80,8),none⟩,
   ⟨c.base+161,5,some (c.frame+88,8),none⟩,
   ⟨c.base+166,3,none,none⟩,
   ⟨c.base+169,6,none,none⟩]

theorem readParam (e : Boundary rights c s) (h : At c s t (c.base+146))
    {i : Nat} (_hi : i < c.a.q.topicCount)
    (cur : Cursor c t i)
    (val : peek t.mem (c.frame+72) = x) :
    ∃ u, Segment rights c.base t (readParamEvents c i) u ∧ At c s u (if x = 0 then c.base+520 else c.base+175) ∧
      u.mem = t.mem ∧
      Cursor c u i ∧
      u.regs.rax = x := by
  have image := loaded e h.frame
  have zstate := cur.state
  have zpeer := cur.peer
  have zoutput := cur.output
  have zindex := cur.index
  have ztopic := cur.topic
  have zlimit := cur.limit
  have grant37 := e.reads _ (.inl (c.localAt 72 (by decide) (by decide)))
  have grant38 := e.reads _ (.inl (c.localAt 64 (by decide) (by decide)))
  have grant39 := e.reads _ (.inl (c.localAt 80 (by decide) (by decide)))
  have grant40 := e.reads _ (.inl (c.localAt 88 (by decide) (by decide)))
  simp [peek] at val
  have tgt42 := e.target 520 (by decide)
  let path : List (Fin 182) := [37, 38, 39, 40, 41, 42]
  let u := roll t path
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get] at zstate zpeer zoutput zindex ztopic zlimit grant37 grant38 grant39 grant40 tgt42
  have proof : Located c.base t path ∧ trace t path = readParamEvents c i ∧
      (∀ o ∈ readParamEvents c i, permits rights o) ∧
      u.ms = none ∧ u.rip = (if x = 0 then c.base+520 else c.base+175) ∧ u.regs.rsp = c.frame ∧ u.mem = t.mem ∧
      kept t u ∧ (u.mxcsr >>> 7) &&& 63#32 = 63#32 ∧ mxcsrRC u.mxcsr = 0 ∧
      u.regs.r15 = t.regs.r15 ∧
      u.regs.rbx = t.regs.rbx ∧
      u.regs.r14 = t.regs.r14 ∧
      u.regs.rbp = t.regs.rbp ∧
      u.regs.r12 = t.regs.r12 ∧
      u.regs.r13 = t.regs.r13 ∧
      u.regs.rax = x := by
    simp [u,path,trace,Located,roll,effect,plus,load,store,callEffect,zero,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,permits,destination,
      Cpu.setXmm,Cpu.getXmm,Xmms.set,Xmms.get,kept,retained,BehaviourPenalty.X86_64.Masked,
      arith,compareLow,varithLow,varithCall,Size.bits,show (Size.q == Size.q) = true by decide,
      Binary64.add,Binary64.sub,Binary64.mul,ShellSize.X86_64.trunc_quad,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,MplexEmit.X86_64.belowEq,
      ScoreMeshLeave.X86_64.cmpBelow,Value.isZero,Cpu.setMdPair,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get,
      readParamEvents,image,h.ipAt,h.stack,h.live,h.masked,h.rounding,zstate,zpeer,zoutput,zindex,ztopic,zlimit,grant37,grant38,grant39,grant40,tgt42,val]
    split <;> rename_i cond <;> simp [Binary64.less,cond,h.stack,h.masked,h.rounding,zstate,zpeer,zoutput,zindex,ztopic,zlimit,grant37,grant38,grant39,grant40]
  obtain ⟨loc,tr,ok,live,pc,sp,mem,keep,mask,rc,samestate,samepeer,sameoutput,sameindex,sametopic,samelimit,out⟩ := proof
  have atEnd : At c s u (if x = 0 then c.base+520 else c.base+175) :=
    ⟨⟨live,by rw [mem];exact h.frame,h.keep.trans keep,by rw [mem];exact h.saved,mask,rc⟩,pc,sp⟩
  have post : Cursor c u i := ⟨⟨samestate.trans cur.state,samepeer.trans cur.peer,sameoutput.trans cur.output⟩,sameindex.trans cur.index,sametopic.trans cur.topic,samelimit.trans cur.limit⟩
  exact ⟨u,tr ▸ loc.run e.rightsCode (tr.symm ▸ ok),atEnd,mem,post,out⟩

end Libp2p.PeerScore.X86_64
