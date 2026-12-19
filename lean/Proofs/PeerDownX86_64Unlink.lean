import Proofs.PeerDownClose
import Proofs.PeerDownX86_64Emit
namespace Libp2p.PeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable)
open MeshRemove.X86_64 (thenWrite widen unchanged)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000


theorem unlink (e : Boundary rights c s) (h : At c s t (c.base+181)) (slots : Slots c s t.mem) :
    ∃ u, Segment rights c.base t (unlinkEvents c) u ∧ At c s u (c.base+220) ∧
      u.mem = (poke (poke (poke t.mem (c.a.peer+8) (BitVec.allOnes 64)) (c.a.peer+80) (BitVec.allOnes 64)) (c.a.peer+88) (BitVec.allOnes 64)) ∧ u.mxcsr = t.mxcsr ∧ ptr u = c.a.state ∧ arg u = c.a.request ∧ u.regs.rdx = c.a.peer := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have g36_0 := (e.reads (c.frame+48) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  have g37_0 := (e.reads (c.frame+56) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  have g38_0 := (e.reads (c.frame+72) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))
  have g39_0 := (e.writes (c.a.peer+8) (.inr (.inl (.inr (.inl rfl)))))
  have d39_0 := storeStable (x:=c.a.peer+8) e h.stable (.inr (.inl (.inr (.inl rfl)))) (BitVec.allOnes 64)
  have img39 := loaded e d39_0
  have g40_0 := (e.writes (c.a.peer+80) (.inr (.inl (.inr (.inr (.inl rfl))))))
  have d40_0 := storeStable (x:=c.a.peer+80) e d39_0 (.inr (.inl (.inr (.inr (.inl rfl))))) (BitVec.allOnes 64)
  have img40 := loaded e d40_0
  have g41_0 := (e.writes (c.a.peer+88) (.inr (.inl (.inr (.inr (.inr (.inl rfl)))))))
  have d41_0 := storeStable (x:=c.a.peer+88) e d40_0 (.inr (.inl (.inr (.inr (.inr (.inl rfl)))))) (BitVec.allOnes 64)
  have state := slots.state
  have req := slots.request
  have peer := slots.peer
  simp [word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret] at ip sp live img state req peer g36_0 g37_0 g38_0 g39_0 img39 g40_0 img40 g41_0
  let path : List (Fin 69) := [36, 37, 38, 39, 40, 41]
  have run : Located c.base t path ∧ trace t path = unlinkEvents c ∧ (∀ o ∈ unlinkEvents c, permits rights o) := by
    simp [path,trace,Located,roll,unlinkEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,state,req,peer,g36_0,g37_0,g38_0,g39_0,img39,g40_0,img40,g41_0,show BitVec.allOnes 64 = 18446744073709551615#64 by decide]
  let u := roll t path
  have memory : u.mem = (poke (poke (poke t.mem (c.a.peer+8) (BitVec.allOnes 64)) (c.a.peer+80) (BitVec.allOnes 64)) (c.a.peer+88) (BitVec.allOnes 64)) := by
    simp [u,path,trace,Located,roll,unlinkEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,state,req,peer,g36_0,g37_0,g38_0,g39_0,img39,g40_0,img40,g41_0,show BitVec.allOnes 64 = 18446744073709551615#64 by decide]
  have stable : Stable c.owned s.mem u.mem := memory.symm ▸ d41_0
  have held : Held c s u := by
    apply move h.toHeld _ stable
    all_goals simp [u,path,trace,Located,roll,unlinkEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,state,req,peer,g36_0,g37_0,g38_0,g39_0,img39,g40_0,img40,g41_0,show BitVec.allOnes 64 = 18446744073709551615#64 by decide]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨held,?_,?_⟩,memory,?_⟩
  all_goals simp [u,path,trace,Located,roll,unlinkEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,state,req,peer,g36_0,g37_0,g38_0,g39_0,img39,g40_0,img40,g41_0,show BitVec.allOnes 64 = 18446744073709551615#64 by decide]

end Libp2p.PeerDown.X86_64
