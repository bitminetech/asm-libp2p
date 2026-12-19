import Proofs.PeerDownX86_64Publish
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
set_option maxHeartbeats 1200000


theorem copyJob (e : Boundary rights c s) (h : At c s t (c.base+116))
    (peer : arg t = c.a.peer) (size : t.regs.rax = word c.a.q.id.length)
    (record : t.regs.rdx = c.a.record) :
    ∃ u, Segment rights c.base t (copyJobEvents c) u ∧ Held c s u ∧ u.rip = c.base-94480 ∧ u.regs.rsp = (c.frame-8) ∧
      u.mem = (poke (poke (poke (poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0)) (c.frame+40) (word c.a.q.id.length)) (c.frame-8) (c.base+181)) ∧ u.mxcsr = t.mxcsr ∧ ptr u = c.work ∧ arg u = c.a.source ∧ u.regs.rdx = c.a.target := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have g26_0 := (e.writes (c.frame) (.inl (.inl rfl)))
  have d26_0 := storeStable (x:=c.frame) e h.stable (.inl (.inl rfl)) (0)
  have img26 := loaded e d26_0
  have g27_0 := (e.writes (c.frame+8) (.inl (.inr (.inl rfl))))
  have d27_0 := storeStable (x:=c.frame+8) e d26_0 (.inl (.inr (.inl rfl))) (48)
  have img27 := loaded e d27_0
  have g28_0 := (e.writes (c.frame+16) (.inl (.inr (.inr (.inl rfl)))))
  have d28_0 := storeStable (x:=c.frame+16) e d27_0 (.inl (.inr (.inr (.inl rfl)))) (48)
  have img28 := loaded e d28_0
  have g29_0 := (e.writes (c.frame+24) (.inl (.inr (.inr (.inr (.inl rfl))))))
  have d29_0 := storeStable (x:=c.frame+24) e d28_0 (.inl (.inr (.inr (.inr (.inl rfl))))) (0)
  have img29 := loaded e d29_0
  have g30_0 := (e.writes (c.frame+32) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have d30_0 := storeStable (x:=c.frame+32) e d29_0 (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (0)
  have img30 := loaded e d30_0
  have g31_0 := (e.writes (c.frame+40) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  have d31_0 := storeStable (x:=c.frame+40) e d30_0 (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (word c.a.q.id.length)
  have img31 := loaded e d31_0
  have g35_0 := (e.writes (c.frame-8) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))))
  have d35_0 := storeStable (x:=c.frame-8) e d31_0 (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (c.base+181)
  have canonicalAt := e.copyPC
  simp [word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret] at ip sp live img peer size record g26_0 img26 g27_0 img27 g28_0 img28 g29_0 img29 g30_0 img30 g31_0 img31 g35_0 canonicalAt
  let path : List (Fin 69) := [26, 27, 28, 29, 30, 31, 32, 33, 34, 35]
  have run : Located c.base t path ∧ trace t path = copyJobEvents c ∧ (∀ o ∈ copyJobEvents c, permits rights o) := by
    simp [path,trace,Located,roll,copyJobEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,peer,size,record,g26_0,img26,g27_0,img27,g28_0,img28,g29_0,img29,g30_0,img30,g31_0,img31,g35_0,canonicalAt,Args.source,Args.target]
  let u := roll t path
  have memory : u.mem = (poke (poke (poke (poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0)) (c.frame+40) (word c.a.q.id.length)) (c.frame-8) (c.base+181)) := by
    simp [u,path,trace,Located,roll,copyJobEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,peer,size,record,g26_0,img26,g27_0,img27,g28_0,img28,g29_0,img29,g30_0,img30,g31_0,img31,g35_0,canonicalAt,Args.source,Args.target]
  have stable : Stable c.owned s.mem u.mem := memory.symm ▸ d35_0
  have held : Held c s u := by
    apply move h.toHeld _ stable
    all_goals simp [u,path,trace,Located,roll,copyJobEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,peer,size,record,g26_0,img26,g27_0,img27,g28_0,img28,g29_0,img29,g30_0,img30,g31_0,img31,g35_0,canonicalAt,Args.source,Args.target]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),held,?_,?_,memory,?_⟩
  all_goals simp [u,path,trace,Located,roll,copyJobEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,peer,size,record,g26_0,img26,g27_0,img27,g28_0,img28,g29_0,img29,g30_0,img30,g31_0,img31,g35_0,canonicalAt,Args.source,Args.target]

end Libp2p.PeerDown.X86_64
