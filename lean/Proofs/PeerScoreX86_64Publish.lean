import Proofs.PeerScoreX86_64Compute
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

theorem Saved.output (e : Boundary rights c s) (h : Slots c s m) (v : Word) :
    Slots c s (poke m c.a.output v) := by
  have stable := PeerEvict.X86_64.Stable.word (P := covers c.a.output 8)
    (m := m) (n := m) (p := c.a.output) (v := v) (fun _ _ => rfl) (fun _ hh => hh)
  intro j hj
  have slot := c.localAt (144-8*j) (by omega) (by omega)
  exact (stable.read (p := c.frame+word (144-8*j)) (fun b hb ho =>
    e.stackApart b (e.slot _ slot b hb) (.inr (.inr ho)))).trans (h j hj)

def publishEvents (c : Call)  : List Observation :=
  [⟨c.base+737,5,none,some (c.a.output,8)⟩]

theorem publish (e : Boundary rights c s) (h : At c s t (c.base+737))
    (cur : Context c t) (value : low t .x0 = x) :
    ∃ u, Segment rights c.base t (publishEvents c) u ∧ At c s u (c.base+742) ∧
      peek u.mem c.a.output = x := by
  have image := loaded e h.frame
  have wr := e.writes _ (.inr rfl)
  simp [low,Cpu.getXmm,Xmms.get] at value
  let path : List (Fin 182) := [172]
  let u := roll t path
  have pr : Located c.base t path ∧ trace t path = publishEvents c ∧
      (∀ a ∈ publishEvents c, permits rights a) ∧ u.ms = none ∧
      u.rip = c.base+742 ∧ u.regs.rsp = c.frame ∧ u.mem = poke t.mem c.a.output x ∧
      kept t u ∧ u.mxcsr = t.mxcsr := by
    simp [u,path,trace,Located,roll,effect,plus,load,store,callEffect,zero,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,permits,destination,
      Cpu.setXmm,Cpu.getXmm,Xmms.set,Xmms.get,kept,retained,BehaviourPenalty.X86_64.Masked,
      arith,compareLow,varithLow,varithCall,Size.bits,show (Size.q == Size.q) = true by decide,
      Binary64.add,Binary64.sub,Binary64.mul,ShellSize.X86_64.trunc_quad,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,MplexEmit.X86_64.belowEq,
      ScoreMeshLeave.X86_64.cmpBelow,Value.isZero,Cpu.setMdPair,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,low,Cpu.getXmm,Xmms.get,image,h.stack,h.live,h.masked,h.ipAt,cur.output,wr,value,publishEvents]
  obtain ⟨loc,tr,ok,live,pc,sp,mem,keep,rc⟩ := pr
  refine ⟨u,tr ▸ loc.run e.rightsCode (tr.symm ▸ ok),
    ⟨⟨live,?_,h.keep.trans keep,?_,by rw [rc];exact h.masked,
      by rw [rc];exact h.rounding⟩,pc,sp⟩,?_⟩
  · rw [mem];exact Same.writeAt e h.frame (.inr rfl) _
  · rw [mem];exact Saved.output e h.saved _
  · rw [mem,localRead]

end Libp2p.PeerScore.X86_64
