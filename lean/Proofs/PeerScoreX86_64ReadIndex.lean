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

def readIndexEvents (c : Call)  : List Observation :=
  [⟨c.base+83,5,some (c.frame+56,8),none⟩,
   ⟨c.base+88,3,none,none⟩,
   ⟨c.base+91,3,none,none⟩,
   ⟨c.base+94,7,some (c.a.state+1352,8),none⟩]

theorem readIndex (e : Boundary rights c s) (h : At c s t (c.base+83))
    (cur : Context c t)
    (val : peek t.mem (c.frame+56) = word c.a.index) :
    ∃ u, Segment rights c.base t (readIndexEvents c) u ∧ At c s u (c.base+101) ∧
      u.mem = t.mem ∧
      Context c u ∧
      u.regs.rbp = word c.a.index ∧
      u.regs.r12 = 0 ∧
      u.regs.r13 = word c.a.q.topicCount := by
  have image := loaded e h.frame
  have zstate := cur.state
  have zpeer := cur.peer
  have zoutput := cur.output
  have grant23 := e.reads _ (.inl (c.localAt 56 (by decide) (by decide)))
  have perm26 := e.reads _ (.inr (.inl (e.geometry.headerRead (k:=1352) (by decide))))
  have val26 := h.frame.wordAt e (e.geometry.headerRead (k:=1352) (by decide))
  have data26 := val26.trans e.inputs.topicCount
  simp [peek,word] at val
  let path : List (Fin 182) := [23, 24, 25, 26]
  let u := roll t path
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get] at zstate zpeer zoutput grant23 perm26 data26
  have proof : Located c.base t path ∧ trace t path = readIndexEvents c ∧
      (∀ o ∈ readIndexEvents c, permits rights o) ∧
      u.ms = none ∧ u.rip = (c.base+101) ∧ u.regs.rsp = c.frame ∧ u.mem = t.mem ∧
      kept t u ∧ (u.mxcsr >>> 7) &&& 63#32 = 63#32 ∧ mxcsrRC u.mxcsr = 0 ∧
      u.regs.r15 = t.regs.r15 ∧
      u.regs.rbx = t.regs.rbx ∧
      u.regs.r14 = t.regs.r14 ∧
      u.regs.rbp = word c.a.index ∧
      u.regs.r12 = 0 ∧
      u.regs.r13 = word c.a.q.topicCount := by
    simp [u,path,trace,Located,roll,effect,plus,load,store,callEffect,zero,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,permits,destination,
      Cpu.setXmm,Cpu.getXmm,Xmms.set,Xmms.get,kept,retained,BehaviourPenalty.X86_64.Masked,
      arith,compareLow,varithLow,varithCall,Size.bits,show (Size.q == Size.q) = true by decide,
      Binary64.add,Binary64.sub,Binary64.mul,ShellSize.X86_64.trunc_quad,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,MplexEmit.X86_64.belowEq,
      ScoreMeshLeave.X86_64.cmpBelow,Value.isZero,Cpu.setMdPair,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get,
      readIndexEvents,image,h.ipAt,h.stack,h.live,h.masked,h.rounding,zstate,zpeer,zoutput,grant23,perm26,data26,val,Value.trunc,Size.mask]
  obtain ⟨loc,tr,ok,live,pc,sp,mem,keep,mask,rc,samestate,samepeer,sameoutput,out⟩ := proof
  have atEnd : At c s u (c.base+101) :=
    ⟨⟨live,by rw [mem];exact h.frame,h.keep.trans keep,by rw [mem];exact h.saved,mask,rc⟩,pc,sp⟩
  have post : Context c u := ⟨samestate.trans cur.state,samepeer.trans cur.peer,sameoutput.trans cur.output⟩
  exact ⟨u,tr ▸ loc.run e.rightsCode (tr.symm ▸ ok),atEnd,mem,post,out⟩

end Libp2p.PeerScore.X86_64
