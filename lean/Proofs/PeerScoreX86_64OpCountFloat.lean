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

def opCountFloatEvents (c : Call)  : List Observation :=
  [⟨c.base+657,5,none,none⟩]

theorem opCountFloat (e : Boundary rights c s) (h : At c s t (c.base+657))
    (cur : Context c t)
    (in0 : low t .x0 = x)
    (inrax : t.regs.rax = y)
    (top : y.getLsbD 63 = false) :
    ∃ u, Segment rights c.base t (opCountFloatEvents c) u ∧ At c s u (c.base+662) ∧
      u.mem = t.mem ∧
      Context c u ∧
      low u .x0 = x ∧
      low u .x1 = (i2f binary64 true 0 y).1 := by
  have image := loaded e h.frame
  have zstate := cur.state
  have zpeer := cur.peer
  have zoutput := cur.output
  have flag := controlConvert t.mxcsr y top
  try simp at flag
  let path : List (Fin 182) := [156]
  let u := roll t path
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get] at in0 inrax zstate zpeer zoutput
  have proof : Located c.base t path ∧ trace t path = opCountFloatEvents c ∧
      (∀ o ∈ opCountFloatEvents c, permits rights o) ∧
      u.ms = none ∧ u.rip = (c.base+662) ∧ u.regs.rsp = c.frame ∧ u.mem = t.mem ∧
      kept t u ∧ (u.mxcsr >>> 7) &&& 63#32 = 63#32 ∧ mxcsrRC u.mxcsr = 0 ∧
      u.regs.r15 = t.regs.r15 ∧
      u.regs.rbx = t.regs.rbx ∧
      u.regs.r14 = t.regs.r14 ∧
      low u .x0 = x ∧
      low u .x1 = (i2f binary64 true 0 y).1 := by
    simp [u,path,trace,Located,roll,effect,plus,load,store,callEffect,zero,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,permits,destination,
      Cpu.setXmm,Cpu.getXmm,Xmms.set,Xmms.get,kept,retained,BehaviourPenalty.X86_64.Masked,
      arith,compareLow,varithLow,varithCall,Size.bits,show (Size.q == Size.q) = true by decide,
      Binary64.add,Binary64.sub,Binary64.mul,ShellSize.X86_64.trunc_quad,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,MplexEmit.X86_64.belowEq,
      ScoreMeshLeave.X86_64.cmpBelow,Value.isZero,Cpu.setMdPair,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get,
      opCountFloatEvents,image,h.ipAt,h.stack,h.live,h.masked,h.rounding,in0,inrax,zstate,zpeer,zoutput,flag.1,flag.2.1,flag.2.2,toFloat,cvtsi2Low,Cpu.getReg]
  obtain ⟨loc,tr,ok,live,pc,sp,mem,keep,mask,rc,samestate,samepeer,sameoutput,out⟩ := proof
  have atEnd : At c s u (c.base+662) :=
    ⟨⟨live,by rw [mem];exact h.frame,h.keep.trans keep,by rw [mem];exact h.saved,mask,rc⟩,pc,sp⟩
  have post : Context c u := ⟨samestate.trans cur.state,samepeer.trans cur.peer,sameoutput.trans cur.output⟩
  exact ⟨u,tr ▸ loc.run e.rightsCode (tr.symm ▸ ok),atEnd,mem,post,out⟩

end Libp2p.PeerScore.X86_64
