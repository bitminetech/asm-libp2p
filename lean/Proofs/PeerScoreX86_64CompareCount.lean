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

def compareCountEvents (c : Call)  : List Observation :=
  [⟨c.base+631,5,some (c.frame+40,8),none⟩,
   ⟨c.base+636,6,some (c.frame+32,8),none⟩,
   ⟨c.base+642,7,some (c.a.state+1008,8),none⟩,
   ⟨c.base+649,3,none,none⟩,
   ⟨c.base+652,2,none,none⟩]

theorem compareCount (e : Boundary rights c s) (h : At c s t (c.base+631))
    (cur : Context c t)
    (total : peek t.mem (c.frame+32) = x)
    (cnt : peek t.mem (c.frame+40) = count c.a.q) :
    ∃ u, Segment rights c.base t (compareCountEvents c) u ∧ At c s u (if count c.a.q ≤ c.a.q.ipThreshold then c.base+683 else c.base+654) ∧
      u.mem = t.mem ∧
      Context c u ∧
      low u .x0 = x ∧
      u.regs.rax = count c.a.q ∧
      u.regs.rcx = c.a.q.ipThreshold := by
  have image := loaded e h.frame
  have zstate := cur.state
  have zpeer := cur.peer
  have zoutput := cur.output
  have grant150 := e.reads _ (.inl (c.localAt 40 (by decide) (by decide)))
  have grant151 := e.reads _ (.inl (c.localAt 32 (by decide) (by decide)))
  have perm152 := e.reads _ (.inr (.inl (e.geometry.headerRead (k:=1008) (by decide))))
  have val152 := h.frame.wordAt e (e.geometry.headerRead (k:=1008) (by decide))
  have data152 := val152.trans e.inputs.ipThreshold
  simp [peek] at total cnt
  have tgt154 := e.target 683 (by decide)
  let path : List (Fin 182) := [150, 151, 152, 153, 154]
  let u := roll t path
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get] at zstate zpeer zoutput grant150 grant151 perm152 data152 tgt154
  have proof : Located c.base t path ∧ trace t path = compareCountEvents c ∧
      (∀ o ∈ compareCountEvents c, permits rights o) ∧
      u.ms = none ∧ u.rip = (if count c.a.q ≤ c.a.q.ipThreshold then c.base+683 else c.base+654) ∧ u.regs.rsp = c.frame ∧ u.mem = t.mem ∧
      kept t u ∧ (u.mxcsr >>> 7) &&& 63#32 = 63#32 ∧ mxcsrRC u.mxcsr = 0 ∧
      u.regs.r15 = t.regs.r15 ∧
      u.regs.rbx = t.regs.rbx ∧
      u.regs.r14 = t.regs.r14 ∧
      low u .x0 = x ∧
      u.regs.rax = count c.a.q ∧
      u.regs.rcx = c.a.q.ipThreshold := by
    simp [u,path,trace,Located,roll,effect,plus,load,store,callEffect,zero,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,permits,destination,
      Cpu.setXmm,Cpu.getXmm,Xmms.set,Xmms.get,kept,retained,BehaviourPenalty.X86_64.Masked,
      arith,compareLow,varithLow,varithCall,Size.bits,show (Size.q == Size.q) = true by decide,
      Binary64.add,Binary64.sub,Binary64.mul,ShellSize.X86_64.trunc_quad,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,MplexEmit.X86_64.belowEq,
      ScoreMeshLeave.X86_64.cmpBelow,Value.isZero,Cpu.setMdPair,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get,
      compareCountEvents,image,h.ipAt,h.stack,h.live,h.masked,h.rounding,zstate,zpeer,zoutput,grant150,grant151,perm152,data152,tgt154,total,cnt]
    split <;> rename_i cond <;> simp [Binary64.less,cond,h.stack,h.masked,h.rounding,zstate,zpeer,zoutput,grant150,grant151,perm152,data152]
  obtain ⟨loc,tr,ok,live,pc,sp,mem,keep,mask,rc,samestate,samepeer,sameoutput,out⟩ := proof
  have atEnd : At c s u (if count c.a.q ≤ c.a.q.ipThreshold then c.base+683 else c.base+654) :=
    ⟨⟨live,by rw [mem];exact h.frame,h.keep.trans keep,by rw [mem];exact h.saved,mask,rc⟩,pc,sp⟩
  have post : Context c u := ⟨samestate.trans cur.state,samepeer.trans cur.peer,sameoutput.trans cur.output⟩
  exact ⟨u,tr ▸ loc.run e.rightsCode (tr.symm ▸ ok),atEnd,mem,post,out⟩

end Libp2p.PeerScore.X86_64
