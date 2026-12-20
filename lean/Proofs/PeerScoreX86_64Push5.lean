import Proofs.PeerScoreX86_64Pushed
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
set_option maxRecDepth 100000
set_option maxHeartbeats 470000

def push5Events (c : Call)  : List Observation :=
  [⟨c.base+8,2,none,some (c.frame+104,8)⟩]

theorem push5 (e : Boundary rights c s) (h : Pushed c s t 5 (c.base+8)) :
    ∃ u, Segment rights c.base t (push5Events c) u ∧ Pushed c s u 6 (c.base+10) := by
  have image := loaded e h.frame
  have slot := c.localAt 104 (by decide) (by decide)
  have wr := e.writes _ (.inl slot)
  simp [word] at wr
  let path : List (Fin 182) := [5]
  let u := roll t path
  have pr : Located c.base t path ∧ trace t path = push5Events c ∧
      (∀ a ∈ push5Events c, permits rights a) ∧ u.ms = none ∧
      u.rip = c.base+10 ∧ u.regs = {s.regs with rsp := c.frame+word 104} ∧
      u.mem = poke t.mem (c.frame+104) s.regs.r15 ∧ kept t u ∧ u.mxcsr = s.mxcsr := by
    simp [u,path,trace,Located,roll,effect,plus,load,store,callEffect,zero,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,permits,destination,
      Cpu.setXmm,Cpu.getXmm,Xmms.set,Xmms.get,kept,retained,BehaviourPenalty.X86_64.Masked,
      arith,compareLow,varithLow,varithCall,Size.bits,show (Size.q == Size.q) = true by decide,
      Binary64.add,Binary64.sub,Binary64.mul,ShellSize.X86_64.trunc_quad,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,MplexEmit.X86_64.belowEq,
      ScoreMeshLeave.X86_64.cmpBelow,Value.isZero,Cpu.setMdPair,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get,Cpu.push,Cpu.writeMem,Size.bytes,BitVec.sub_eq_add_neg,
      push5Events,image,wr,h.pc,h.regs,h.live,h.csr,e.masked]
  obtain ⟨loc,tr,ok,live,pc,regs,mem,keep,csr⟩ := pr
  refine ⟨u,tr ▸ loc.run e.rightsCode (tr.symm ▸ ok),live,pc,regs,?_,?_,h.keep.trans keep,csr⟩
  · rw [mem];exact Same.writeAt e h.frame (.inl slot) _
  · rw [mem]
    have next := Saved.next e h.saved (by decide)
    simp [savedValue,word] at next ⊢
    exact next

end Libp2p.PeerScore.X86_64
