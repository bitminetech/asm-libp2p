import Proofs.CandidatesX86_64Flow
import Proofs.GossipPeerDownX86_64Flow
namespace Libp2p.GossipPeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable)
open MeshRemove.X86_64 (thenWrite widen unchanged)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000


variable {cell topic count : Word} {row : Row}
theorem callMesh (e : Boundary rights c s)
    (h : At c s t (c.base+104))
    (slots : Slots c s t.mem cell topic count)
    (cellAt : ptr t = cell) (topicAt : arg t = topic) :
    ∃ u, Segment rights c.base t (prepareLeave c) u ∧ Held c s u ∧
      u.rip = c.base+8896 ∧ u.regs.rsp = c.frame-8 ∧
      u.mem = poke t.mem (c.frame-8) (c.base+119) ∧ u.mxcsr = t.mxcsr ∧
      ptr u = cell ∧ arg u = topic ∧ u.regs.rdx = c.a.time ∧ u.regs.rcx = c.a.scoring := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have canon := e.target 8896 (by decide)
  have time := slots.time
  have cfg := slots.cfg
  have g25_0 := (e.reads (c.frame+8) (.inl (.inl rfl)))
  have g26_0 := (e.reads (c.frame+16) (.inl (.inr (.inl rfl))))
  have g27_0 := (e.writes (c.frame-8) (.inl (.inr (.inr (.inr (.inr (.inr rfl)))))))
  simp [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret] at ip sp live img time cfg cellAt topicAt canon g25_0 g26_0 g27_0
  let path : List (Fin 61) := [25, 26, 27]
  have run : Located c.base t path ∧ trace t path = prepareLeave c ∧ (∀ o ∈ prepareLeave c, permits rights o) := by
    simp [path,trace,Located,roll,prepareLeave,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,time,cfg,cellAt,topicAt,canon,g25_0,g26_0,g27_0]
  let u := roll t path
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · simp [u,path,trace,Located,roll,prepareLeave,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,time,cfg,cellAt,topicAt,canon,g25_0,g26_0,g27_0]
    · have mem : u.mem = poke t.mem (c.frame-8) (c.base+119) := by
        simp [u,path,trace,Located,roll,prepareLeave,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,time,cfg,cellAt,topicAt,canon,g25_0,g26_0,g27_0]
      rw [mem]
      exact storeStable (x:=c.frame-8) e h.stable (.inl (.inr (.inr (.inr (.inr (.inr rfl)))))) _
    · apply Eq.trans _ h.saved
      simp [u,path,trace,Located,roll,prepareLeave,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,time,cfg,cellAt,topicAt,canon,g25_0,g26_0,g27_0]
  · simp [u,path,trace,Located,roll,prepareLeave,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,time,cfg,cellAt,topicAt,canon,g25_0,g26_0,g27_0]

end Libp2p.GossipPeerDown.X86_64
