import Models.PeerScoreX86_64ABI
import Proofs.PeerScoreX86_64Publish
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

def restoreEvents (c : Call)  : List Observation :=
  [⟨c.base+742,2,none,none⟩,
   ⟨c.base+744,4,none,none⟩,
   ⟨c.base+748,2,some (c.frame+104,8),none⟩,
   ⟨c.base+750,2,some (c.frame+112,8),none⟩,
   ⟨c.base+752,2,some (c.frame+120,8),none⟩,
   ⟨c.base+754,2,some (c.frame+128,8),none⟩,
   ⟨c.base+756,1,some (c.frame+136,8),none⟩,
   ⟨c.base+757,1,some (c.frame+144,8),none⟩,
   ⟨c.base+758,1,some (c.stack,8),none⟩]

theorem restore (e : Boundary rights c s) (h : At c s t (c.base+742)) :
    ∃ u, Segment rights c.base t (restoreEvents c) u ∧ u.mem = t.mem ∧ Restored c s u := by
  have image := loaded e h.frame
  have link : t.mem.readSize .q c.stack = c.caller := by
    have init := e.link
    rw [ret,e.sp] at init
    exact (PeerEvict.X86_64.Stable.read h.frame (p:=c.stack)
      (fun a ha own => e.returnApart _ own ha)).trans init
  have pop : c.frame + 152#64 = c.stack := BitVec.sub_add_cancel _ _
  have grant := e.reads _ (.inr (.inr rfl))
  have v0 := h.saved 0 (by decide)
  have p0 := e.reads _ (.inl (c.localAt 144 (by decide) (by decide)))
  have v1 := h.saved 1 (by decide)
  have p1 := e.reads _ (.inl (c.localAt 136 (by decide) (by decide)))
  have v2 := h.saved 2 (by decide)
  have p2 := e.reads _ (.inl (c.localAt 128 (by decide) (by decide)))
  have v3 := h.saved 3 (by decide)
  have p3 := e.reads _ (.inl (c.localAt 120 (by decide) (by decide)))
  have v4 := h.saved 4 (by decide)
  have p4 := e.reads _ (.inl (c.localAt 112 (by decide) (by decide)))
  have v5 := h.saved 5 (by decide)
  have p5 := e.reads _ (.inl (c.localAt 104 (by decide) (by decide)))
  simp [peek,word,savedValue] at v0 p0 v1 p1 v2 p2 v3 p3 v4 p4 v5 p5
  let path : List (Fin 182) := [173, 174, 175, 176, 177, 178, 179, 180, 181]
  let u := roll t path
  have pr : Located c.base t path ∧ trace t path = restoreEvents c ∧
      (∀ a ∈ restoreEvents c, permits rights a) ∧ u.mem = t.mem ∧ u.regs.rax = 0 ∧
      u.ms = none ∧ u.rip = c.caller ∧ u.regs.rsp = c.stack+8 ∧ kept t u ∧
      u.regs.rbx = s.regs.rbx ∧
      u.regs.rbp = s.regs.rbp ∧
      u.regs.r12 = s.regs.r12 ∧
      u.regs.r13 = s.regs.r13 ∧
      u.regs.r14 = s.regs.r14 ∧
      u.regs.r15 = s.regs.r15 := by
    simp [u,path,trace,Located,roll,effect,plus,load,store,callEffect,zero,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,permits,destination,
      Cpu.setXmm,Cpu.getXmm,Xmms.set,Xmms.get,kept,retained,BehaviourPenalty.X86_64.Masked,
      arith,compareLow,varithLow,varithCall,Size.bits,show (Size.q == Size.q) = true by decide,
      Binary64.add,Binary64.sub,Binary64.mul,ShellSize.X86_64.trunc_quad,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,MplexEmit.X86_64.belowEq,
      ScoreMeshLeave.X86_64.cmpBelow,Value.isZero,Cpu.setMdPair,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get,restoreEvents,image,h.live,h.ipAt,h.stack,h.masked,e.resume,pop,
      link,grant,v0,p0,v1,p1,v2,p2,v3,p3,v4,p4,v5,p5,Value.trunc,Size.mask]
  obtain ⟨loc,tr,ok,mem,st,live,pc,sp,keep,rest⟩ := pr
  obtain ⟨bx,bp,r12,r13,r14,r15⟩ := rest
  exact ⟨u,tr ▸ loc.run e.rightsCode (tr.symm ▸ ok),mem,st,live,pc,sp,
    h.keep.trans keep,bx,bp,r12,r13,r14,r15⟩

def events (c : Call) := computeEvents c ++ (publishEvents c ++ restoreEvents c).map Event.localStep

theorem complete (e : Boundary rights c s) (lib : Linked rights c s) :
    ∃ u, Path rights c s (events c) u ∧ Restored c s u ∧ Same c s u.mem ∧
      peek u.mem c.a.output = (reference .x86_64 c.a.q).2 := by
  obtain ⟨_,r1,h1,c1,total⟩ := compute e lib
  obtain ⟨_,r2,h2,value⟩ := publish e h1 c1 total
  obtain ⟨u,r3,mem,post⟩ := restore e h2
  exact ⟨u,r1.append (.localSteps (r2.append r3)),post,by rw [mem];exact h2.frame,by rw [mem];exact value⟩

end Libp2p.PeerScore.X86_64
