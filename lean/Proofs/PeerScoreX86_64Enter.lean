import Proofs.PeerScoreX86_64Push0
import Proofs.PeerScoreX86_64Push1
import Proofs.PeerScoreX86_64Push2
import Proofs.PeerScoreX86_64Push3
import Proofs.PeerScoreX86_64Push4
import Proofs.PeerScoreX86_64Push5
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
set_option maxHeartbeats 28000000

def beginFrameEvents (c : Call)  : List Observation :=
  [⟨c.base+10,4,none,none⟩,
   ⟨c.base+14,3,none,none⟩,
   ⟨c.base+17,3,none,none⟩,
   ⟨c.base+20,3,none,none⟩]

theorem beginFrame (e : Boundary rights c s) (h : Pushed c s t 6 (c.base+10)) :
    ∃ u, Segment rights c.base t (beginFrameEvents c) u ∧ At c s u (c.base+23) ∧
      Context c u ∧ u.regs.rdx = c.a.now ∧ u.regs.rsi = c.a.peer := by
  have image := loaded e h.frame
  let path : List (Fin 182) := [6,7,8,9]
  let u := roll t path
  have pr : Located c.base t path ∧ trace t path = beginFrameEvents c ∧
      (∀ a ∈ beginFrameEvents c, permits rights a) ∧ u.ms = none ∧
      u.rip = c.base+23 ∧ u.regs.rsp = c.frame ∧ u.mem = t.mem ∧ kept t u ∧
      u.mxcsr = s.mxcsr ∧ u.regs.r15 = c.a.state ∧ u.regs.rbx = c.a.peer ∧
      u.regs.r14 = c.a.output ∧ u.regs.rdx = c.a.now ∧ u.regs.rsi = c.a.peer := by
    simp [u,path,trace,Located,roll,effect,plus,load,store,callEffect,zero,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,permits,destination,
      Cpu.setXmm,Cpu.getXmm,Xmms.set,Xmms.get,kept,retained,BehaviourPenalty.X86_64.Masked,
      arith,compareLow,varithLow,varithCall,Size.bits,show (Size.q == Size.q) = true by decide,
      Binary64.add,Binary64.sub,Binary64.mul,ShellSize.X86_64.trunc_quad,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,MplexEmit.X86_64.belowEq,
      ScoreMeshLeave.X86_64.cmpBelow,Value.isZero,Cpu.setMdPair,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get,BitVec.sub_eq_add_neg,beginFrameEvents,image,h.pc,h.regs,
      h.live,h.csr,e.masked,e.state,e.peer,e.now,e.output]
  obtain ⟨loc,tr,ok,live,pc,sp,mem,keep,rc,a,b,d,n,p⟩ := pr
  exact ⟨u,tr ▸ loc.run e.rightsCode (tr.symm ▸ ok),
    ⟨⟨live,by rw [mem];exact h.frame,h.keep.trans keep,by rw [mem];exact h.saved,
      by rw [rc];exact e.masked,by rw [rc];exact e.rounding⟩,pc,sp⟩,⟨a,b,d⟩,n,p⟩

def enterEvents (c : Call) :=
  push0Events c ++ push1Events c ++ push2Events c ++ push3Events c ++ push4Events c ++
    push5Events c ++ beginFrameEvents c

theorem enter (e : Boundary rights c s) :
    ∃ t, Segment rights c.base s (enterEvents c) t ∧ At c s t (c.base+23) ∧
      Context c t ∧ t.regs.rdx = c.a.now ∧ t.regs.rsi = c.a.peer := by
  have h : Pushed c s s 0 (c.base+0) := by
    refine ⟨e.live,by simpa using e.start,?_,Same.refl _ _,fun _ h => False.elim (by omega),rfl,rfl⟩
    have init : c.frame+word (152-8*0) = s.regs.rsp := by
      rw [e.sp];exact BitVec.sub_add_cancel _ _
    rw [init]
  obtain ⟨_,r0,h0⟩ := push0 e h
  obtain ⟨_,r1,h1⟩ := push1 e h0
  obtain ⟨_,r2,h2⟩ := push2 e h1
  obtain ⟨_,r3,h3⟩ := push3 e h2
  obtain ⟨_,r4,h4⟩ := push4 e h3
  obtain ⟨_,r5,h5⟩ := push5 e h4
  obtain ⟨t,r6,out⟩ := beginFrame e h5
  exact ⟨t,(((((r0.append r1).append r2).append r3).append r4).append r5).append r6,out⟩

end Libp2p.PeerScore.X86_64
