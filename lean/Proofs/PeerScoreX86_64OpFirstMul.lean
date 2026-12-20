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

def opFirstMulEvents (c : Call) (i : Nat) : List Observation :=
  [⟨c.base+431,6,some (c.a.cell i+24,8),none⟩,
   ⟨c.base+437,6,some (c.a.params i+32,8),none⟩,
   ⟨c.base+443,4,none,none⟩]

theorem opFirstMul (e : Boundary rights c s) (h : At c s t (c.base+431))
    {i : Nat} (hi : i < c.a.q.topicCount)
    (cur : Active c t i)
    (in2 : low t .x2 = x) :
    ∃ u, Segment rights c.base t (opFirstMulEvents c i) u ∧ At c s u (c.base+447) ∧
      u.mem = t.mem ∧
      Active c u i ∧
      low u .x2 = x ∧
      low u .x0 = Binary64.mul .x86_64 (c.a.q.topic i).first (c.a.q.topic i).firstWeight := by
  have image := loaded e h.frame
  have zstate := cur.state
  have zpeer := cur.peer
  have zoutput := cur.output
  have zindex := cur.index
  have ztopic := cur.topic
  have zlimit := cur.limit
  have zparams := cur.params
  have zcell := cur.cell
  have perm107 := e.reads _ (.inr (.inl (e.geometry.cellRead (k:=24) hi (by decide))))
  have val107 := h.frame.wordAt e (e.geometry.cellRead (k:=24) hi (by decide))
  have data107 := val107.trans (e.inputs.topic i hi).first
  have perm108 := e.reads _ (.inr (.inl (e.geometry.paramsRead (k:=32) hi (by decide))))
  have val108 := h.frame.wordAt e (e.geometry.paramsRead (k:=32) hi (by decide))
  have data108 := val108.trans (e.inputs.topic i hi).firstWeight
  have flag := controlMul t.mxcsr (c.a.q.topic i).first (c.a.q.topic i).firstWeight
  try simp at flag
  let path : List (Fin 182) := [107, 108, 109]
  let u := roll t path
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get] at in2 zstate zpeer zoutput zindex ztopic zlimit zparams zcell perm107 data107 perm108 data108
  have proof : Located c.base t path ∧ trace t path = opFirstMulEvents c i ∧
      (∀ o ∈ opFirstMulEvents c i, permits rights o) ∧
      u.ms = none ∧ u.rip = (c.base+447) ∧ u.regs.rsp = c.frame ∧ u.mem = t.mem ∧
      kept t u ∧ (u.mxcsr >>> 7) &&& 63#32 = 63#32 ∧ mxcsrRC u.mxcsr = 0 ∧
      u.regs.r15 = t.regs.r15 ∧
      u.regs.rbx = t.regs.rbx ∧
      u.regs.r14 = t.regs.r14 ∧
      u.regs.rbp = t.regs.rbp ∧
      u.regs.r12 = t.regs.r12 ∧
      u.regs.r13 = t.regs.r13 ∧
      u.regs.r11 = t.regs.r11 ∧
      u.regs.r10 = t.regs.r10 ∧
      low u .x2 = x ∧
      low u .x0 = Binary64.mul .x86_64 (c.a.q.topic i).first (c.a.q.topic i).firstWeight := by
    simp [u,path,trace,Located,roll,effect,plus,load,store,callEffect,zero,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,permits,destination,
      Cpu.setXmm,Cpu.getXmm,Xmms.set,Xmms.get,kept,retained,BehaviourPenalty.X86_64.Masked,
      arith,compareLow,varithLow,varithCall,Size.bits,show (Size.q == Size.q) = true by decide,
      Binary64.add,Binary64.sub,Binary64.mul,ShellSize.X86_64.trunc_quad,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,MplexEmit.X86_64.belowEq,
      ScoreMeshLeave.X86_64.cmpBelow,Value.isZero,Cpu.setMdPair,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get,
      opFirstMulEvents,image,h.ipAt,h.stack,h.live,h.masked,h.rounding,in2,zstate,zpeer,zoutput,zindex,ztopic,zlimit,zparams,zcell,perm107,data107,perm108,data108,flag.1,flag.2.1,flag.2.2]
  obtain ⟨loc,tr,ok,live,pc,sp,mem,keep,mask,rc,samestate,samepeer,sameoutput,sameindex,sametopic,samelimit,sameparams,samecell,out⟩ := proof
  have atEnd : At c s u (c.base+447) :=
    ⟨⟨live,by rw [mem];exact h.frame,h.keep.trans keep,by rw [mem];exact h.saved,mask,rc⟩,pc,sp⟩
  have post : Active c u i := ⟨⟨⟨samestate.trans cur.state,samepeer.trans cur.peer,sameoutput.trans cur.output⟩,sameindex.trans cur.index,sametopic.trans cur.topic,samelimit.trans cur.limit⟩,sameparams.trans cur.params,samecell.trans cur.cell⟩
  exact ⟨u,tr ▸ loc.run e.rightsCode (tr.symm ▸ ok),atEnd,mem,post,out⟩

end Libp2p.PeerScore.X86_64
